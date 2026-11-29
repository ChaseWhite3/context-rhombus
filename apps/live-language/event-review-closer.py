"""Read-only adapter to Closer's test bridge; the Rhombus worker supplies events."""
import json
import sys
from pathlib import Path

sys.dont_write_bytecode = True
root = Path(sys.argv[1]).resolve()
sys.path.insert(0, str(root / "mojo" / "exports"))
import event_bridge

request = json.load(sys.stdin)
fixture = json.loads(event_bridge.FIXTURE.read_text())
case = fixture["cases"][0]
case.pop("expected", None)
case["name"] = "Rhombus event review"
case["events"] = [
    {"id": e["id"], "verb": e["verb"], "roles": {e["role"]: e["target"], "On": e["on"]}}
    for e in request["events"]
]
case["things"].update({"simulator-2": "Simulator", "sound": "Verb"})
fixture["cases"] = [case]
fixture["revision"] = request["sourceHash"]
record = event_bridge.exchange(fixture, 0, "event-review-input.json")
# Retain the exporter's JSON occurrence paths. The UI maps event IDs/slots to
# separately reported Rhombus syntax ranges; these are not source spans from Closer.
record["source"]["rhombus"] = {
    "path": "apps/live-language/examples/event-review.rhm",
    "hash": request["sourceHash"],
}
json.dump(record, sys.stdout)
