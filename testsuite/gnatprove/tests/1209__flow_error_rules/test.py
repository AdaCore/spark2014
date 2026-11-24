import json
from pathlib import Path

from test_support import (
    capture_prove_all,
    find_sarif_results,
    find_sarif_rules,
    sarif_msg_text,
    sarif_result_property,
    sarif_rule_property,
)

output = capture_prove_all(mode="flow")

# Flow errors use the ordinary error channel and still stop further analysis.
unit = json.loads(Path("gnatprove/update.spark").read_text())
assert unit["stop_reason"] == "STOP_REASON_ERROR_FLOW", unit["stop_reason"]
assert not any(item["severity"] == "error" for item in unit["flow"])
assert any(item["rule"] == "FLOW_VARIABLE_INPUT" for item in unit["warn_error"])


for obsolete in (
    "CRITICAL_GLOBAL_MISSING",
    "NON_VOLATILE_FUNCTION_WITH_VOLATILE_EFFECTS",
    "SIDE_EFFECTS",
):
    assert not find_sarif_rules(rule_id=obsolete), obsolete

for rule_id, reference, code in (
    ("FLOW_VARIABLE_INPUT", "", "E0007"),
    ("FLOW_PART_OF_PRIVATE_PART", "SPARK RM 7.2.6(2)", None),
):
    results = find_sarif_results(rule_id=rule_id)
    rules = find_sarif_rules(rule_id=rule_id)
    assert len(results) == 1, (rule_id, results)
    assert len(rules) == 1, (rule_id, rules)
    result, rule = results[0], rules[0]
    message = sarif_msg_text(result)
    assert message in output, message
    assert result["level"] == "error"
    assert reference in message
    assert sarif_result_property(result, "explainCode", "gnatprove") == code
    assert sarif_rule_property(rule, "explainCode", "gnatprove") is None
    assert sarif_rule_property(rule, "explainCommand", "gnatprove") is None
    assert "help" not in rule
    print("SARIF rule:", rule["id"])
    print("SARIF message:", message)
    print("CLI message:", message)
    if code:
        command = sarif_result_property(result, "explainCommand", "gnatprove")
        assert command == f"gnatprove --explain={code}"
        assert f"[{code}]" in output and command in output
        print("SARIF explainCode:", code)
        print("SARIF explainCommand:", command)
