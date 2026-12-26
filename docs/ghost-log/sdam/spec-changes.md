# mongo-rust-driver SDAM: spec changes

Changes to the specification, the theorem or its views after the first proof, each with its reason.

| Change | Reason |
|---|---|
| `Worker` keeps the history of every operation with the description it left (`all_done`, `did`), and `run_client` runs any sequence of messages and selections | The top theorem took the client's calls as a premise. Now the code shows it, and a message that is dropped or taken for another one fails |
| `Choice` has all four results of a selection, and `NoServer` is allowed only if none of the allowed servers has a pool | A selection could have said "none" at any time |
| `called`, `grew` and `stepped` name one step of a run | With `st[c]` and `st[c + 1]` in one quantifier a wrong claim ran Verus out of resources instead of failing |
