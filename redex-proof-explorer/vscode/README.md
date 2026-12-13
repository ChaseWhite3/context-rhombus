# Reflex

Open your model’s folder as a trusted workspace.

In the allegory tutorial, type `math(allegory(R followed_by ` and press **Ctrl+Space**. Reflex shows **Expected a relation operand.** Choose `host(…)` to put the cursor inside its parentheses. The menu now says **Expected a Rhombus expression producing a RelationTerm.** Bindings with that static hint rank first.

`followed_by` is a local Rhombus macro. Its right operand uses the relation parser, so it inherits that parser’s completions. Authors of a new parser can import `rhombus-redex/operand-completion.rhm` and call `report_operand` on the operand identifier to supply their own hint, eligible bindings, and optional call snippets. Reflex expands an in-memory copy of the current buffer, which can run compile-time macros. The module’s run-time body is never invoked.

For the DFAM model, try **Ctrl+Space** after `active_knob then ` inside `allegory(...)`. Suggestions show the source and target of each compatible relation. For a complete route, type `allegory(SequencerStep -> PitchCV, )` below the DFAM definitions and request completion before the closing parenthesis. Choosing a route inserts ordinary `then` code. Reflex uses visible Rhombus bindings, including inferred endpoints on named compositions. Operands with unknown endpoints remain available below typed suggestions.

For the Redex explorer views, open a saved `.rkt` file.

For a grammar defined with `define-language`, click **Open Grammar Tree** above the definition and place the cursor on a BNF alternative. In Chapter 4’s `4-9.rkt`, click `(C e)` on line 20 to see how the context `(hole x)` is formed. Click its inference bar to return to that alternative. To inspect your own term, choose a language and nonterminal, enter a term and click **Build tree**.

Hover over `C` or `e` in the selected alternative to see its subterm and tree branch. Hover over a branch to highlight the corresponding occurrence in the rule and the source file. Keyboard focus in the panel also shows these links.

Choose **Math view** in the Grammar Tree to see mathematical terms and inference bars. Click symbols or bars to highlight the BNF alternatives used for them. **Outline** shows the source-oriented tree. The mathematical judgments describe formation in your grammar.

An open Grammar Tree also follows the cursor inside a local named reduction rule with a grammar domain. On line 29 of `redex-if.rkt`, the **test integer** bar shows `(integer? 7) → ⊤`, where ⊤ means `#t`. Click that bar to highlight the reduction clause. Expand **Full step** to see the surrounding `if`, or choose **Before step** and **After step** to inspect its formation trees. Select a role in the symbol key to highlight its occurrences. If you entered a term by hand, choose **Use cursor term** to follow the rule. With automatic builds off, **Build rule example** runs the lookup.

For a file with `(stepper relation input)`, Reflex spins while Redex builds the reduction graph. Click **Reflex: Open Reduction Stepper** to step through it beside your source. If the file has several calls, place the cursor inside one or click **Reflex: Choose Call**. You can still open its grammar with **Reflex: Open Grammar Tree** in the Command Palette.

Use **Reflex: Choose Reflex View…** to see the destinations for a source file. In the Reduction Stepper, each outcome shows one math reduction. A source-linked rule bar takes you to its clause. **Inspect term in Grammar Tree** opens the grammar with the current term.

To add a stepper, click **Create Stepper…** in the Grammar Tree. **Guided draft** asks for a relation and starting term, or one concrete before/after rewrite for a grammar-only file. Its steps are numbered, you can go back, and each term is checked against the grammar when you press Enter. **Draft with MCP Chat** opens **MCP Chat Setup** beside the source.

- **Claude Code** uses the existing login in Anthropic’s VS Code extension. Choose **Open in Claude Code** to register the folder’s Reflex tools and open a new tab with the request filled in. Review it and press Send. Use `/mcp` inside Claude Code to check the session’s tools. Claude Code 2.1.72 or newer is required. For a multi-root workspace, open the model’s folder as the first root.
- **VS Code Chat** uses the models available in VS Code’s Chat panel. Choose **Start Server…**, select a tool-capable model, then click **Continue to Chat** to review the request. Use **Manage Models…** to set up a provider. For your own Anthropic key, choose **Add Anthropic API Key…**. On VS Code 1.102–1.103, choose your model in Chat’s picker.

Click **Review Stepper Draft** in the notification or run **Reflex: Review Stepper Draft** from the Command Palette to see the proposed code, then choose **Add to Editor** or **Add, Save and Open Reduction Stepper**.

Automatic builds are on by default and can run the module’s initialization code. To switch to manual builds, hover over Reflex and open **Automatic build settings**. You can always run **Reflex: Build Proof and Open Explorer** from the Command Palette.

Reflex requires `racket` on the extension host’s PATH and the Redex packages used by your model. It supports two-argument Redex stepper calls in `#lang racket` and `#lang racket/base`.
