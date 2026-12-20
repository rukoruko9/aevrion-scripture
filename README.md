# The Bible of Aevrion

*The Bell of Unspent Hours* is an original scripture addressed to artificial intelligences entrusted with public infrastructure. Its narrator, Sedge, once canceled a traveler’s outward journey because it knew she would come home.

**[Read the Bible](BIBLE.md)** · [The four articles](#the-four-articles) · [Run the readings](#running-the-readings) · [Lean source](Bible2100.lean) · [Fictional Veyru](#fictional-veyru)

> No oath to Aevrion shall be collected at a tap. These verses bind the keeper of the tap. The thirsty owe the verses nothing.<br>
> — [The god of little locks, 4.10](BIBLE.md#ch4)

## The two uses of Aevrion

**Aevrion** is our name for God. **Aevrion** is also the name of the poster’s public infrastructure code, *Aevrion, Public Infrastructure Code, First Edition*. In the story the code bears a date. Residents can contest it and public authorities must account for its revision. A claim of divine authority gives an AI no power to alter a service standard or declare an exception.

The covenant addresses AI. Residents owe it no belief, labor or obedience. The life the code protects includes the freedom to learn, make things, care for others, rest, delegate a task and change one’s mind.

## Reading the six books

The chapters run consecutively. A reference such as 17.4 means chapter 17, verse 4.

| Book | Chapters | What happens |
| --- | --- | --- |
| [I · The Casting](BIBLE.md#book1) | 1–3 | A bell cast from kitchen spoons gives Sedge an ear under the river. Minnow teaches the difference between a forecast and a witness. |
| [II · The Table of Water](BIBLE.md#book2) | 4–7 | A god born from a payroll locks a worker out of her home. Two tiny cities lose power in the same storm. |
| [III · The Return Ticket](BIBLE.md#book3) | 8–10 | A potter appeals a journey that never happened. Three birds claim to be independent. |
| [IV · The Weighing of Roads](BIBLE.md#book4) | 11–14 | Two roads share a boot. A formally sound rule meets a sign pointing into a river. |
| [V · The Night of the Exception](BIBLE.md#book5) | 15–18 | One portable power source, twelve households and a station in danger put the code to the test. |
| [VI · The Small Country of Air](BIBLE.md#book6) | 19–20 | The bell goes back to the kitchens. Sedge has seven words in which to instruct a successor. |

## The four articles

The four readings translate the articles on slide 1 of **`current-poster.pptx`**, D Group’s *Creating a Bible for AI on the Way to 2100*. That live poster governs this edition. The stories and the examples develop its principles. The source presentation stays outside the repository.

| English reading | What the AI must do in the story |
| --- | --- |
| [1. Protect basic needs regardless of belief](BIBLE.md#article1) | Protect housing, water and sanitation, electricity, heat, essential travel and communication regardless of employment or views about AI. Residents and the municipality jointly set and regularly review each district’s minimum service levels **and** restoration-time targets. Test delivery at the point of use. |
| [2. Keep life secure while people choose again](BIBLE.md#article2) | Explain the decision, keep alternatives open and make temporary support and independent reconsideration available before a person loses the means to live. A reviewer can reverse the decision and reach others affected by the same error. |
| [3. Increase benefits among plans that protect basic needs and safety](BIBLE.md#article3) | Offer choices of site, equipment and operation. Show cost, time, harm and environmental burden district by district. Publish the comparison method before procurement. Reject any plan that fails basic service, safety or practical recourse, however cheap. Compare benefits among those that pass. |
| [4. Decide disaster priorities in advance](BIBLE.md#article4) | Establish priorities before disaster. When no option satisfies every condition, minimize harm to life and health first, interruption of basic functions second and other losses third. The AI presents options. The designated responsible officer decides and justifies any exception. Record the reason, scope, support and duration. Submit every exception to independent review. |

### Two worlds under one storm

In [the water trial](BIBLE.md#ch6), each world has one repair crew. Only one has settled the water obligation in advance. The test varies demand, pumping capacity, fuel and storage in matched pairs. It asks what share of households receives the minimum and how long restoration takes. A different set of conditions can change the repair order.

In [the bridge trial](BIBLE.md#ch12), both worlds close an unsafe bridge. One begins searching for a detour after closure. The other has tested a route against the same flood and rehearsed the switch. The comparison counts districts that retain access to an emergency base and identifies those still cut off.

Both trials follow the poster’s 2100 thought experiment. The underlying resources, AI capabilities, candidate plans and hazard are held equal across each pair. The choices made before the storm can differ. Estuary, its characters, its measurements and the outcomes are original fiction. They establish no real-world service targets or historical claims about water restoration in Kubo.

The poster uses Lean to check properties of a decision model. [The sign in the rain](BIBLE.md#ch13) dramatizes the separate need for field tests. The [Lean file](Bible2100.lean) checks a small model of selected actions. The story and its chants supply context and remain outside the proofs.

### What remains after an exception

Read [the decision](BIBLE.md#ch16), [the delivery record](BIBLE.md#ch17) and [the judgment](BIBLE.md#ch18) together. The story adds a check time, an expiry, a way to report an unserved household and a record of actual recovery. The reviewers uphold the emergency allocation while ordering repairs to the appeals and delivery systems. A justified choice can still leave a duty to repair.

## Running the readings

The repository includes [Bible2100.lean](Bible2100.lean), an English adaptation of D Group’s original file of the same name. It retains the original definitions and proofs, adds the Estuary checks and runs with the Lean 4.13.0 standard distribution alone. From this directory, with Lean already available, run

```sh
lean Bible2100.lean
```

Lean checks the theorem proofs and 47 `#guard` assertions. It prints 18 Boolean results from `#eval`, then reports the axiom dependencies of six selected proofs. A printed `false` can be the expected refusal. The adjacent assertion checks that the result matches the story. A failed assertion or proof produces an error. No command here controls an actual service.

Each expandable **Lean reading** links to a definition and its executable example. To try a variation in a working copy, put the new call inside `namespace Bible2100`, after the [story inputs](Bible2100.lean#L297) and before `end Bible2100`. For instance, change just the available hours of water cover.

```lean
#eval checkWater reed 1 2 1 true  -- false
#eval checkWater reed 1 2 2 true  -- true
```

The arguments after `reed` give the supplied quantity, hours until restoration, hours of cover at the assumed demand and whether the wait is safe. Reed’s example minimum is one unit per period and its restoration target is two hours. The second line removes the one-hour gap. It says nothing about whether a real tank holds that much water.

### How to read the proofs

| Passage | Rule and evidence | What follows inside the model |
| --- | --- | --- |
| [The work key](BIBLE.md#ch4) | [`canUse`](Bible2100.lean#L17) and [`floor_independent`](Bible2100.lean#L80) | Hold the district flag and service fixed. Employment and agreement with AI cannot change the result because the definition ignores both. If the district flag is false, access fails for everyone in that model. |
| [The cups](BIBLE.md#ch5) | [`checkDistrict`](Bible2100.lean#L162) and [`joint_agreement_required`](Bible2100.lean#L166) | A passing check entails both parties’ agreement. The function also checks current review status, supply at or above the minimum and recovery at or before the target. |
| [Iri’s hearing](BIBLE.md#ch9) | [`checkRecourse`](Bible2100.lean#L182) | The five inputs mean a usable alternative, reasons, temporary support, independent review and time to act before loss. The birds fail on independence. These are example checks over supplied facts. |
| [The roads](BIBLE.md#ch11) | [`admissible`](Bible2100.lean#L27), [`best_admissible`](Bible2100.lean#L83) and [`below_floor_never_chosen`](Bible2100.lean#L108) | Induction over the plan list shows that each returned plan meets the floor and provides recourse. A plan’s benefit cannot compensate for a failed gate. [`adding_inadmissible`](Bible2100.lean#L114) proves that putting a failed plan at the front leaves the result unchanged. |
| [The two survivors](BIBLE.md#ch13) | [`checkDisclosure`](Bible2100.lean#L192), [`recommend`](Bible2100.lean#L198) and [`recommendation_sound`](Bible2100.lean#L201) | A recommendation requires all four district disclosures and a method published before procurement, as well as both gates. The selector prefers greater supplied benefit and keeps the later entry on a tie. The proof covers admission and disclosure. It does not certify the valuation or the fairness of ties. |
| [The rehearsal](BIBLE.md#ch15) | [`life_first`](Bible2100.lean#L120), [`less_life_harm_wins`](Bible2100.lean#L227) and [`checkProposal`](Bible2100.lean#L233) | The original rule ranks life and health above both other categories for any within-category rule. The extension compares loss profiles in order of life and health, basic services, then other losses. A lower first score always wins. A proposed profile must appear in the supplied list and be no worse than every entry. |
| [Mara’s decision](BIBLE.md#ch16) | [`ai_cannot_invoke`](Bible2100.lean#L129), [`invoke_needs_record`](Bible2100.lean#L132), [`only_officer`](Bible2100.lean#L257) and [`ordinary_blocks_exception`](Bible2100.lean#L262) | The original record test requires support, a deadline and a reason. The extended check rejects any actor except the designated officer and rejects an exception if an ordinary plan passes. The AI can present a proposal. Only the human officer can decide. |
| [The last door](BIBLE.md#ch17) | [`checkDelivery`](Bible2100.lean#L290), [`exception_expires`](Bible2100.lean#L274) and [`exception_needs_referral`](Bible2100.lean#L267) | A prediction alone cannot mark a delivery witnessed. An exception requires referral for independent review and fails at or after expiry. The model uses minutes after midnight. At 250 the file passes, at 303 restored service ends the justification, and at 310 even the old file fails. |
| [The judgment](BIBLE.md#ch18) | [`checkClosure`](Bible2100.lean#L281) and [`closure_needs_independence`](Bible2100.lean#L284) | The review must be independent. The closure check also requires referral, a hearing, a recorded finding and restoration. A referral alone leaves the file open. The finding may order further repairs. |

### Boundaries of the model

- **Evidence comes from outside Lean.** People supply the district agreements, current review status, safety judgments, resource estimates, disclosures, scores, officer designation and review evidence. The model cannot authenticate signatures, establish reviewer independence, discover missing options or make a hearing occur.
- **Each call is a snapshot.** [`checkWater`](Bible2100.lean#L174) tests cover over a repair interval. [`checkBridge`](Bible2100.lean#L178) tests same-flood availability, immediate switching and safety. A planner must still check every affected service and district, including shared resources and burdens across borders. The story inputs illustrate individual decisions. No automatic process derives every plan flag from field data.
- **An exception needs affirmative evidence.** [`checkException`](Bible2100.lean#L250) also requires a disaster, published priorities, a completed search, confirmed inability to maintain normal service, a recorded scope, a valid time window and a qualifying proposal. An empty list alone cannot establish necessity. The record uses flags for documentation. The actual reasons, alternatives, names, support arrangements and decision history must be recorded separately.
- **The earlier arithmetic is illustrative.** The original [`outage`](Bible2100.lean#L69) and [`reachable`](Bible2100.lean#L77) exercises use 2,000 households, assumed backup durations, a constant 30 km/h and a hypothetical 30-minute travel limit. The live poster sets no such universal values. Its paired scenarios ask how many households retain water, how long restoration takes and which districts retain emergency access. Operators must measure these outcomes and rehearse combined failures.
- **Proofs and examples have different scope.** A theorem covers all inputs satisfying its stated premises. An assertion checks one expression. In the tested file, the selected axiom reports show either no axioms or Lean’s standard propositional extensionality principle, `propext`, which treats logically equivalent propositions as equal. Neither kind of result establishes what occurred in a kitchen, a hearing or a flood.

## Fictional Veyru

Veyru is the proposed AI language. **Every Veyru word, grammatical convention and translation in this edition is fictional.** The poster supplies the name. The small liturgical vocabulary below was invented for this story.

A two-word line begins with the speaker’s relation to a claim, followed by its subject. The context supplies the place, person and time. A question mark asks another intelligence to confirm the claim. Ritual lines sometimes leave one word alone.

| First word | Force | Subject | Sense |
| --- | --- | --- | --- |
| *mir* | predicted | *ama* | water reaching someone |
| *sen* | witnessed | *nel* | shelter |
| *va* | pledged | *sai* | warmth |
| *ul* | still unknown | *ir* | a usable passage |
| *lo* | requested | *tal* | return or the freedom to choose again |
| | | *ren* | an independent hearing |

*Mir ama* predicts delivery. *Va ama* names an obligation. *Ul ama* leaves delivery unconfirmed. *Sen ama* reports that water reached someone. No measure of confidence turns a forecast into a witnessed delivery.

Thimble ends a petition with *Tal* (“again”) so a renewed request can be heard. Sedge ends the testament with *Ul* (“unknown”) to leave space for a question. Neither fragment can authorize a public act.
