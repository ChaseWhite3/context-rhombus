# Reflex

Reflex lets you explore a Redex model from its Racket source in VS Code. Use **Reflex** in the bottom status bar to build a term's formation tree from a grammar or follow the reductions of a `stepper` call. Click **Open Proof Tree** above a judgment form to build the derivation of a judgment. The bundled lambda-calculus example also has a terminal proof renderer.

## Install in VS Code

In desktop VS Code 1.102 or newer, run **Extensions: Install from VSIX…** from the Command Palette and select [reflex-0.18.0.vsix](reflex-0.18.0.vsix). You can also install it from a terminal in this directory.

```sh
code --install-extension ./reflex-0.18.0.vsix
```

VS Code needs `racket` on its PATH and the Redex packages your model imports. If you installed **Redex Proof Explorer** previously, uninstall that extension when switching to **Reflex**. VS Code lists them under separate extension IDs.

## Choose a view

The editor links say which panel opens beside the source. Click **Open Grammar Tree** above a language definition to see how a term is formed, **Open Reduction Stepper** above a stepper call to follow evaluation, or **Open Proof Tree** above a judgment form to see why a judgment holds. In the Reduction Stepper, **Inspect term in Grammar Tree** carries the current term back to its grammar. If the relation declares a local nonterminal domain, Reflex selects it and builds the tree. In the bundled proof example, **Proof Tree** shows the original judgment and its premises.

Hover over the Reflex status item and choose **Choose a Reflex view…**, or run **Reflex: Choose Reflex View…**. The picker lists the destinations for that file and describes what opens.

## Create a stepper with a guided draft or MCP Chat

1. Open a saved Racket source in a trusted folder. In its Grammar Tree, enter a term and click **Create Stepper…** to carry the term forward. You can also run **Reflex: Create Stepper…** directly from the editor.
2. Choose **Guided draft** to supply the inputs locally, or **Draft with MCP Chat** to open **MCP Chat Setup** beside the source. Choose where to open the request. Reflex defaults to Claude Code when its extension is installed and remembers your choice for this workspace.
3. Choose an existing reduction relation and starting term. For a grammar-only program, supply one specific before/after example. In `4-9.rkt`, you could choose `Lambda` and `e` and request that `((lambda (x) x) y)` step to `y`. This defines one rewrite of the whole term. A general β-reduction rule needs its own substitution and binding semantics. The guided draft numbers its steps and has a Back button. Each term box shows the nonterminal's productions and a sample term. Reflex checks a term against the grammar when you press Enter, and a rejected term stays in the box with the reason.
4. A guided draft opens **Review Stepper Draft**. For a chat proposal, click **Review Stepper Draft** in the notification, or find the saved proposal later with **Reflex: Review Stepper Draft**. Review the code and target file. **Add to Editor** leaves an undoable, unsaved edit. **Add, Save and Open Reduction Stepper** saves it and runs the new call. **Cancel** closes the preview.

![Review Stepper Draft shows the before and after terms, the proposed Racket code and the actions to add or run it](docs/review-stepper-draft.png)

### Draft in Claude Code with your existing login

Choose **Claude Code** under **Open request in**, then click **Open in Claude Code**. The first time, Reflex registers its stepper tools privately for this project using Claude Code’s local MCP configuration. A new Claude Code tab opens with the file, term and tool names filled in. Review the request and send it using your existing Claude Code login. You can also click **Connect Reflex Tools** to register the tools on their own. [Claude Code in VS Code](https://code.claude.com/docs/en/vs-code#launch-a-vs-code-tab-from-other-tools) · [Claude Code MCP scopes](https://code.claude.com/docs/en/mcp#local-scope)

Use Claude Code 2.1.72 or later. In a multi-root window, Claude Code opens new conversations in the first folder. Open the model’s folder in its own window if it is a different root. Use `/mcp` in Claude Code to check the live connection for that session.

### Draft in VS Code Chat

Choose **VS Code Chat** under **Open request in**.

- Under **MCP server**, click **Start Server…** and accept VS Code’s trust prompt if it appears. **Running** means the bundled Reflex server has answered MCP in this window for this folder. **Manage Server…** opens VS Code’s server controls. The local server requires no API key.
- Under **Chat model**, select a model with tool calling or keep **Use current Chat model**. If Claude is already available through your provider, select it here. To use an Anthropic API key, click **Add Anthropic API Key…**. In the current VS Code Language Models editor choose **Add Models → Anthropic** and enter the key in VS Code’s provider setup. **Manage Models…** opens setup for other providers. Return to Reflex to choose the connected model. [VS Code language models](https://code.visualstudio.com/docs/agent-customization/language-models)
- Click **Continue to Chat** to open an unsent Agent request with the source path and your grammar-tree input. On VS Code 1.102–1.103, select your chosen model in Chat’s picker before sending. In Chat’s tool picker, enable **Reflex Stepper Assistant** for this folder if needed. Read and send the request when ready.

The assistant calls `inspect_stepper_source` to list local declarations and `propose_stepper` to queue generated Racket for review. Drafting reads the model’s syntax. Review checks the source revision before applying the edit. You can find the server under **MCP: List Servers** as **Reflex Stepper Assistant · <folder>**. [VS Code MCP servers](https://code.visualstudio.com/docs/agent-customization/mcp-servers)

## Build a term's tree from a grammar

Open a saved `.rkt` file containing a Redex `define-language` declaration in a trusted workspace. Click **Open Grammar Tree** above the language definition and put your cursor on a BNF alternative. In Chapter 4’s `4-9.rkt`, click `(C e)` on line 20. Reflex selects `Lambda` and `C` and shows the formation rule. In its example `(hole x)`, the left child is a context with a hole and the right child is an expression. Click the inference bar to highlight `(C e)` in the editor.

Hover over the first symbol, `C`, in `(C e)` to highlight `hole` in the **Term** field and its branch in the tree. Hover over `e` for `x` and its branch. Hovering over a branch highlights the corresponding symbol in both the panel and the source editor. In the panel, the highlight stays while you hover or focus the symbol with Tab. Hovering in the source editor gives a three-second preview. The same links work for your own term when its tree uses that production at the root. For `(e e)`, the two occurrences stay distinct even when the subterms have the same text.

To try your own term, choose the language and starting nonterminal, enter a Racket datum, and click **Build tree** (⌘+Enter on macOS, Ctrl+Enter elsewhere). Moving the cursor preserves a term you have typed.

For example, in the Chapter 4 `4-9.rkt` grammar, choose **Lambda** and **e** and enter `(lambda (x) (x y))`. The root uses `e ::= (lambda (x) e)`. Its body `(x y)` uses `e ::= (e e)`. Reflex highlights every production used in the editor. Click a node, or focus it and press Enter, to reveal the exact alternative for that occurrence. To try an evaluation context, select **E** and enter `(hole y)`.

![The formation tree for (lambda (x) (x y)) with the application (x y) selected and linked to line 8](docs/grammar-tree.png)

The tree explains how the term belongs to the selected nonterminal. Reflex checks the extracted productions with Redex and reads the input as data. A production example uses the selected alternative at its root. For an independently entered term, matching alternatives are tried in source order. Grammar exploration supports `define-language`, `define-extended-language` and `define-union-language` BNF, including repeated elements. A union gives each nonterminal the alternatives of every language that defines it, and `(prefix L)` renames the nonterminals of `L`. An extended language's base can be defined in the same file or required by a relative path, with `prefix-in`, `only-in` and `rename-in` followed. Reflex reads the base module's source without running it. A node whose production is inherited shows the base file and line, and selecting it opens that file. Binding specifications are accepted because they do not change which terms a nonterminal contains. The panel explains unsupported definitions such as side conditions and bases required from a collection. After you edit a base module in another folder, reopen the Grammar Tree to reload it. [Redex language definitions](https://docs.racket-lang.org/redex/Languages.html)

### View mathematical formation trees

The Grammar Tree opens in **Math view**, with premises above inference bars and conclusions such as `7 ∈ n`. Arithmetic uses infix notation, division uses a fraction, and `#t` / `#f` appear as ⊤ / ⊥. Other language forms retain their constructor names. These judgments explain membership in your declared grammar. The **Before step** and **After step** controls show each side of a witnessed reduction.

Select a symbol or inference bar to highlight the BNF alternative that justifies that occurrence. For example, selecting a number links to `n ::= number`, while selecting the addition operator links to `e ::= (+ e e)`. **Outline** switches to the source-oriented tree.

### Follow a rule with the editor cursor

With the **Grammar Tree** visible, put the cursor inside a named clause of a local `reduction-relation` with a declared grammar domain. Reflex looks for a concrete step from that file. The left side of the clause builds the tree **Before step**. The right side builds the tree **After step**. You can also switch sides in the panel. If you typed a term yourself, choose **Use cursor term** to resume following the editor.

In `redex-if.rkt`, put the cursor on line 29. Above the formation tree, the bar labeled **test integer** shows `(integer? 7) → ⊤`. The arrow is one step from the named input `example`, and ⊤ is the model’s `#t`. Click the bar to highlight the entire reduction clause on lines 28–30. Expand **Full step** to see the same change inside the surrounding `if`. Reflex shows the whole transition when it cannot isolate a unique hole in a context-preserving rule.

Colors follow the proof viewer’s symbol roles. Constructors such as `integer?`, literal values such as `7` and ⊤, and variables each have a theme color. Click **Literal** in the symbol key to highlight every literal in the displayed math. Click a colored symbol to see its role in the key. Each role also links to its definition on Wikipedia.

Reflex reuses matching transitions from an already-built stepper. Otherwise it runs a bounded search from source examples, which evaluates the saved module. With **Reflex: Auto Build** off, choose **Build rule example** to run that search. If no example reaches the rule within the search, the panel says so. You can still enter any concrete term manually.

## Build a proof tree from a judgment form

Open a saved `.rkt` file that defines a judgment form with `define-judgment-form` and a `#:mode`, in a trusted workspace. Click **Build Proof Tree · _name_** above the form, or run **Reflex: Open Proof Tree** from the Command Palette. The panel opens beside the source with the form selected.

Try it with [stlc.rkt](stlc.rkt), a simply typed lambda calculus. Click **Build Proof Tree · types** above `types`. The panel offers the judgments the file already states in `judgment-holds`, `test-judgment-holds` and `build-derivations`, and builds the first one. Each bar has the premises above it, the conclusion below it and the rule name at its right. Select a rule name such as **app** to highlight its clause in the editor.

To prove your own judgment, edit the **Judgment** field and click **Build proof** (⌘+Enter on macOS, Ctrl+Enter elsewhere). Write each input position as a term. An output position can be a pattern, so `(types · (λ (x num) x) t)` asks Redex to find the type. The proof shows the type Redex found. If the judgment has several derivations, step through them with the arrows above the tree. If it has none, the panel says so.

Building a proof runs the saved module, then asks Redex for the derivations with `build-derivations`. The judgment you type is read as data. Unquoted expressions and side conditions in it are rejected. With **Reflex: Auto Build** on, opening the panel builds the file's first example. With it off, the model runs when you click **Build proof**.

A rule name links to its clause when that name is unique within its judgment form in the open file. Premises that are not judgments, such as `where` clauses and side conditions, do not appear in a Redex derivation. Modeless judgment forms are listed as unsupported, because Redex cannot search for their derivations. [Redex judgment forms](https://docs.racket-lang.org/redex/Other_Relations.html)

## Step through a call in your own model

1. Open your model’s folder as a trusted workspace in VS Code. Open the saved `.rkt` file containing `(stepper relation input)`. The input can be an inline `(term ...)` or a variable from the model.
2. Reflex starts building the reduction graph in the background. A spinner in the bottom-right status bar shows the build is running. If the file contains several stepper calls, put the cursor in the one you want or click **Reflex: Choose Call**.
3. When the status bar reads **Reflex: Open Reduction Stepper**, click it to open the prepared result beside the source. Clicking the spinner asks Reflex to open the explorer as soon as the build finishes.

If the file contains both a grammar and a stepper call, the status bar opens the stepper. Use **Reflex: Open Grammar Tree** from the Command Palette to inspect that file’s grammar.

**Reflex: Auto Build** is on by default. Opening or saving a supported file in a trusted folder can evaluate its module initialization while preparing the selected call. For manual builds, hover over Reflex in the status bar, follow **Automatic build settings**, and turn off **Reflex: Auto Build**. Click **Reflex: Build Reduction Stepper** in the status bar when you want to run the model. The Command Palette also has **Reflex: Build Proof and Open Explorer**.

If the explorer is already open on that call, **Reflex: Open Reduction Stepper** returns to the reduction you were inspecting. To run the same call again, for example after editing a module it imports, click **Open Reduction Stepper** above it or place the cursor in the call and run **Reflex: Open Reduction Stepper at Call**.

For example, a file defining an arithmetic relation named `step` can already contain this call.

```racket
(stepper step
         (term (+ 100 (if #t (+ 7 1) (/ 1 0)))))
```

For the `redex-if.rkt` tutorial model, the stepper call starts with `#t` already in the test position. The first reduction is **choose true branch**, yielding `(+ 100 (+ 7 1))`. Two **add** reductions then produce `(+ 100 8)` and `108`. Each outcome has a math arrow and a rule bar. Click a source-linked bar to reveal the named clause, or expand **Result in context** for the enclosing term after a local rewrite. For a relation with multiple successors, choose which reduction to follow. A state with no successors is displayed as **No further reductions**.

![The source-file stepper shows the arithmetic model’s current term, its next add rule, and the reduction just taken](docs/rkt-source-stepper.png)

Reflex supports two-argument Redex `stepper` calls in `#lang racket` and `#lang racket/base`. It captures the relation and term in the call’s lexical scope. Calls inside `module+ main` work too. The panel explores a bounded reduction graph and marks the frontier when it reaches a limit. The bundled lambda-calculus example also offers a symbol legend and links between substitution steps.

## Render the bundled proof in a terminal

From this directory, with Racket installed:

```sh
raco pkg install --auto --skip-installed redex-lib text-block
racket main.rkt
```

The input in `example.term` applies one identity function to another:

```text
─ [var]            ─ [var]
x                  y
─────── [lambda]   ─────── [lambda]
 λx. x              λy. y
─────────────────────────────────── [app]
        (λx. x) (λy. y) ∈ Λ
```

Read $M \in \Lambda$ as “$M$ is an expression in this lambda calculus.” The compact tree writes membership once at the root. A premise displaying $x$ stands for the full judgment $x \in \Lambda$. Each `var` step admits an identifier, each `lambda` step uses the proof for its body, and the final `app` step requires both subterms to belong to the language.

```sh
racket main.rkt example.term
racket main.rkt --full-judgments example.term
racket main.rkt --json example.term
```

A term file contains one Racket datum. Try `(lambda (x) y)`. It has a derivation even though `y` is free. The rule for a variable only checks that it is an identifier in the grammar. To prove that every variable is bound, a judgment would also need to track which names are in scope.

## Inspect the bundled lambda-calculus proof

1. Open the folder containing [example.term](example.term) and [model.rkt](model.rkt) as a trusted workspace. Open `example.term` and click **Reflex: Open Proof Tree** in the status bar, or run **Reflex: Explore Derivation** from the Command Palette.
2. Click a symbol to inspect it. Shift-click to add a second occurrence, or drag a rectangle across the tree. **Show term** and **Show rule** reveal the corresponding input and Redex source. Try selecting the `app` inference bar. The two judgments above it are the premises Redex used to establish the conclusion below it. Turn on **Show ∈ Λ on every line** to expand the premises, or click a symbol to inspect its full judgment.
3. Use the **Symbol legend** to compare occurrences. Click the parameter in $\lambda x.\,x$ and **Parameter binder** lights up. Click **Parameter binder** in the legend to highlight every binder in the tree, then click it again to clear those highlights. **Membership** reveals each $\in$ even in compact mode. The arrow beside each type opens its Wikipedia article.

![The selected application bar lights up Inference bar in the legend. The active Variables button highlights all six variable occurrences in the proof tree.](docs/explore-derivation.png)

When developing the extension, press **F5** in this folder and choose **Run Reflex** to try your source changes in a separate VS Code window.

## Follow a reduction

Open [nested.term](nested.term), run **Reflex: Explore Derivation**, and choose the **Reduction Stepper** tab. This example takes three βᵥ reductions. First the application on the left produces a function. Then the application on the right produces its argument. Finally Redex applies the function to that argument.

**Next reduction** advances by one Redex transition. The **Formation tree** marks the application about to reduce. After you step, it marks the subtree that replaced that application and the next application Redex can reduce. The **Proof Tree** tab keeps the original input with its source links and legend.

**Previous terms** shows the last two expressions leading up to the current state. Hover over an underlined subterm, or tab to it, to highlight its replacement in the very next term. For the older entry, the replacement appears in the next history row. For the newest entry, it appears in the current term. Click the underline or press Enter or Space to return to the formation tree just before that reduction.

You can also trace the last reduction backward. Hover over the replacement in **Current term** or its **Last replacement** node in the formation tree. The application that produced it lights up in the newest history entry. Focusing the replacement with the keyboard shows the same link.

Try stepping twice in [nested.term](nested.term). The current term is `(λx. x) (λy. y)`. Hover over the right-hand `(λy. y)` to see `((λg. g) (λy. y))` light up in **After 1**. Click that earlier application to revisit its tree, or hover over it to follow the reduction forward again.

In this calculus the formation proof follows the shape of the abstract syntax tree. An application has two premises, an abstraction has one premise for its body, and a variable is a leaf. The rule on each bar tells you why that subterm belongs to the language. You can hover over a node or focus it with the keyboard to find its subterm in the current expression.

**Explain this reduction** opens the preview and source walkthrough below the tree. Keep it open as you advance, or use **Next source stop** to follow the grammar and rule for the same reduction. Hover over **parameter**, **argument**, or **occurrence**, or focus the word with the keyboard, to highlight its referent in the current term. As the source arrow moves, two lighter arrows mark the previously visited rule locations.

Try [substitution.term](substitution.term) to see what counts as an occurrence. In the body `(x x) (λx. x)`, both uses in `x x` refer to the outer parameter. The inner abstraction introduces its own `x`. Hovering over **occurrences** highlights just the first two. Applying the reduction replaces each with the argument. Redex may display the inner abstraction with a fresh name such as `λx«3». x«3»`. Its binder and body still refer to each other.

[![Focusing the right-hand identity function in the formation tree highlights the application that produced it in After 1](docs/redex-stepper.png)](docs/redex-stepper.gif)

[Watch the interactive reduction walkthrough.](docs/redex-stepper.gif)

You can also export the walkthrough or open Racket’s native stepper on the same term:

```sh
racket main.rkt --steps nested.term
racket main.rkt --native-stepper nested.term
```

The panel obtains each successor and its rule name with `apply-reduction-relation/tag-with-names`. The native GUI uses the same underlying Redex operation. The GUI command requires a graphical Racket installation with `redex-gui-lib`. [Redex reduction relations](https://docs.racket-lang.org/redex/Reduction_Relations.html) · [Native Redex stepper](https://docs.racket-lang.org/redex/GUI.html)

## Discuss a selection

The optional chat integration requires Node.js 20+ and an MCP-capable chat client. For VS Code Chat, install the server dependencies from this directory:

```sh
npm ci --prefix mcp
```

In the project window, open **MCP: List Servers**, select **reflex** and start the server. Enable its tools in an agent chat that supports MCP. Select a symbol in the proof and use **Ask in Chat**. You can also ask directly:

> Inspect my selection. Which Redex rule justifies this judgment? Highlight the premises that support it, and explain what evidence we would need to infer that the term is closed.

The server provides three tools:

| Tool | What the chat client receives or changes |
| --- | --- |
| `inspect_selection` | The selected occurrences, their roles and source spans, the native Redex judgments, and the source clauses and premises that justify them. A chat draft can pin the revision and occurrence IDs. |
| `proof_overview` | The derivation, its premise relationships, and the IDs available in this revision. |
| `focus_symbols` | A highlight request for occurrences in that revision, with an optional explanation displayed as a chat annotation. |

The extension writes the current selection under `.redex-proof/`. The MCP server reads that snapshot and writes focus requests beside it. Rebuilding the proof gives it a new revision. Chat highlights have their own style so you can compare them with your selection. The model and credentials, if any, come from your chat client. The terminal and proof panel work on their own.

## How the mapping works

- `model.rkt` defines the language and the named `wf` rules. A small macro captures the source spans of each rule, bar, label and judgment name as the rule is defined.
- `main.rkt` reads the term with `read-syntax` and asks Redex for its derivation. Each node uses `derivation-term`, `derivation-name` and `derivation-subs`. The lambda-specific formatter pairs the proof with the matching source subterm and emits mathematical tokens, their roles and their editor ranges. The JSON uses zero-based lines and UTF-16 columns with exclusive ends.
- `text-block` supplies `$/` for the inference bar and `happend` for side-by-side premises. Putting a label at the fraction's baseline aligns it with the bar. The webview uses the same nodes and tokens to lay out selectable elements.

A printed $\lambda$ maps to the input keyword `lambda`. The membership sign $\in$ leads to the `wf` judgment in the applied rule, and $\Lambda$ leads to the `Lambda` language declaration. The inference bar maps to the corresponding bar in `model.rkt`. It records the reasoning step from the judgments above it to the judgment below. Formatting punctuation maps to the form it illustrates, so selecting a grouping mark may highlight a whole form. This symbol-level mapping covers the three named rules of the bundled lambda model. For any other judgment form, use **Open Proof Tree** in its `.rkt` file, which links each rule to its clause and prints terms as Redex writes them.

## Checks and references

```sh
raco test main.rkt model.rkt trace.rkt stlc.rkt vscode/racket/stepper-call.rkt vscode/racket/grammar.rkt vscode/racket/stepper-draft.rkt vscode/racket/judgment.rkt
npm ci --prefix mcp
npm run build:stepper --prefix mcp
npm test --prefix mcp
```

The panel regression test runs the webview at two fixed split-editor widths in headless Chromium. It uses a live Racket trace and a small stand-in for VS Code's message bridge. With Node.js 20+ and Racket installed, set it up once and run it from this directory.

```sh
npm ci --prefix vscode
npm run test:setup --prefix vscode
npm test --prefix vscode
```

The Redex reference documents [judgment forms and derivation records](https://docs.racket-lang.org/redex/Other_Relations.html), [the GUI proof viewer](https://docs.racket-lang.org/redex/GUI.html) and [rendering rules and derivations to picts](https://docs.racket-lang.org/redex/Typesetting.html). The text-block reference covers [horizontal alignment](https://docs.racket-lang.org/text-block/Text_block_combiners_and_basic_operations.html) and [fractions](https://docs.racket-lang.org/text-block/Text_block__maths_and_formulas.html). VS Code documents [starting and using local MCP servers](https://code.visualstudio.com/docs/agent-customization/mcp-servers).
