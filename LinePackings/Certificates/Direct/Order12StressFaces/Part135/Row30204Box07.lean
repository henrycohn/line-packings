module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30204Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30204 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30204_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30204Pattern row30204Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box30204_7_start : Option (Grid 12) := box30204_7_startRows.map Grid.ofRows
private theorem box30204_7_start_eq : (some (angleStart row30204Pattern row30204Cuts (206743370393976, 207112806300908))) = box30204_7_start := by decide +kernel

private def box30204_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_start.bind (run row30204Orientation.signs 9 0xb4a8a8949864a397439798a682a642a66194))).map Grid.toRows)
private def box30204_7_gram0_run0 : Option (Grid 12) := box30204_7_gram0_run0Rows.map Grid.ofRows
private theorem box30204_7_gram0_run0_eq : (box30204_7_start.bind (run row30204Orientation.signs 9 0xb4a8a8949864a397439798a682a642a66194)) = box30204_7_gram0_run0 := by decide +kernel

private theorem box30204_7_gram0_run : box30204_7_start.bind (run row30204Orientation.signs 9 0xb4a8a8949864a397439798a682a642a66194) = box30204_7_gram0_run0 :=
  box30204_7_gram0_run0_eq

private def box30204_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram0_run0 0 0 3 4 (81252656317784) false).map Grid.toRows)
private def box30204_7_gram0_left : Option (Grid 12) := box30204_7_gram0_leftRows.map Grid.ofRows
private theorem box30204_7_gram0_left_eq : splitChild? row30204Orientation.signs box30204_7_gram0_run0 0 0 3 4 (81252656317784) false = box30204_7_gram0_left := by decide +kernel

private def box30204_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram0_run0 0 0 3 4 (81252656317784) true).map Grid.toRows)
private def box30204_7_gram0_right : Option (Grid 12) := box30204_7_gram0_rightRows.map Grid.ofRows
private theorem box30204_7_gram0_right_eq : splitChild? row30204Orientation.signs box30204_7_gram0_run0 0 0 3 4 (81252656317784) true = box30204_7_gram0_right := by decide +kernel

private def box30204_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram0_left.bind (run row30204Orientation.signs 2 0x2153a394))).map Grid.toRows)
private def box30204_7_gram1_run0 : Option (Grid 12) := box30204_7_gram1_run0Rows.map Grid.ofRows
private theorem box30204_7_gram1_run0_eq : (box30204_7_gram0_left.bind (run row30204Orientation.signs 2 0x2153a394)) = box30204_7_gram1_run0 := by decide +kernel

private theorem box30204_7_gram1_run : box30204_7_gram0_left.bind (run row30204Orientation.signs 2 0x2153a394) = box30204_7_gram1_run0 :=
  box30204_7_gram1_run0_eq

private def box30204_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram1_run0 0 0 3 4 (51741845357938) false).map Grid.toRows)
private def box30204_7_gram1_left : Option (Grid 12) := box30204_7_gram1_leftRows.map Grid.ofRows
private theorem box30204_7_gram1_left_eq : splitChild? row30204Orientation.signs box30204_7_gram1_run0 0 0 3 4 (51741845357938) false = box30204_7_gram1_left := by decide +kernel

private def box30204_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram1_run0 0 0 3 4 (51741845357938) true).map Grid.toRows)
private def box30204_7_gram1_right : Option (Grid 12) := box30204_7_gram1_rightRows.map Grid.ofRows
private theorem box30204_7_gram1_right_eq : splitChild? row30204Orientation.signs box30204_7_gram1_run0 0 0 3 4 (51741845357938) true = box30204_7_gram1_right := by decide +kernel

private def box30204_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram1_left.bind (run row30204Orientation.signs 16 0x6072407240314230312074a676a376937493426321534031312032a793a6a364))).map Grid.toRows)
private def box30204_7_gram2_run0 : Option (Grid 12) := box30204_7_gram2_run0Rows.map Grid.ofRows
private theorem box30204_7_gram2_run0_eq : (box30204_7_gram1_left.bind (run row30204Orientation.signs 16 0x6072407240314230312074a676a376937493426321534031312032a793a6a364)) = box30204_7_gram2_run0 := by decide +kernel

private theorem box30204_7_gram2_run : box30204_7_gram1_left.bind (run row30204Orientation.signs 16 0x6072407240314230312074a676a376937493426321534031312032a793a6a364) = box30204_7_gram2_run0 :=
  box30204_7_gram2_run0_eq

private def box30204_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram2_run0 0 0 3 4 (36986439878015) false).map Grid.toRows)
private def box30204_7_gram2_left : Option (Grid 12) := box30204_7_gram2_leftRows.map Grid.ofRows
private theorem box30204_7_gram2_left_eq : splitChild? row30204Orientation.signs box30204_7_gram2_run0 0 0 3 4 (36986439878015) false = box30204_7_gram2_left := by decide +kernel

private def box30204_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram2_run0 0 0 3 4 (36986439878015) true).map Grid.toRows)
private def box30204_7_gram2_right : Option (Grid 12) := box30204_7_gram2_rightRows.map Grid.ofRows
private theorem box30204_7_gram2_right_eq : splitChild? row30204Orientation.signs box30204_7_gram2_run0 0 0 3 4 (36986439878015) true = box30204_7_gram2_right := by decide +kernel

private def box30204_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram2_left.bind (run row30204Orientation.signs 22 0x603232a7a29672969264326476a36083426360439230423032a7608790849864a36440834063874386438043))).map Grid.toRows)
private def box30204_7_gram3_run0 : Option (Grid 12) := box30204_7_gram3_run0Rows.map Grid.ofRows
private theorem box30204_7_gram3_run0_eq : (box30204_7_gram2_left.bind (run row30204Orientation.signs 22 0x603232a7a29672969264326476a36083426360439230423032a7608790849864a36440834063874386438043)) = box30204_7_gram3_run0 := by decide +kernel

private theorem box30204_7_gram3_run : box30204_7_gram2_left.bind (run row30204Orientation.signs 22 0x603232a7a29672969264326476a36083426360439230423032a7608790849864a36440834063874386438043) = box30204_7_gram3_run0 :=
  box30204_7_gram3_run0_eq

def box30204_7_gram3 : Tree 12 := .close 22 0x603232a7a29672969264326476a36083426360439230423032a7608790849864a36440834063874386438043
private theorem box30204_7_gram3_checked : box30204_7_gram3.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram2_left = true :=
  Tree.checkToFrom_close_eq box30204_7_gram3_run (by decide +kernel)

private def box30204_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram2_right.bind (run row30204Orientation.signs 32 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210b2a8b0a8608797a69084326476a37693a0834263a06340632143804387a28230423032a7608793a6a8949864a364826432648763426340638743864380434230))).map Grid.toRows)
private def box30204_7_gram4_run0 : Option (Grid 12) := box30204_7_gram4_run0Rows.map Grid.ofRows
private theorem box30204_7_gram4_run0_eq : (box30204_7_gram2_right.bind (run row30204Orientation.signs 32 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210b2a8b0a8608797a69084326476a37693a0834263a06340632143804387a28230423032a7608793a6a8949864a364826432648763426340638743864380434230)) = box30204_7_gram4_run0 := by decide +kernel

private def box30204_7_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram4_run0.bind (run row30204Orientation.signs 32 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210))).map Grid.toRows)
private def box30204_7_gram4_run32 : Option (Grid 12) := box30204_7_gram4_run32Rows.map Grid.ofRows
private theorem box30204_7_gram4_run32_eq : (box30204_7_gram4_run0.bind (run row30204Orientation.signs 32 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210)) = box30204_7_gram4_run32 := by decide +kernel

private def box30204_7_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram4_run32.bind (run row30204Orientation.signs 19 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231))).map Grid.toRows)
private def box30204_7_gram4_run64 : Option (Grid 12) := box30204_7_gram4_run64Rows.map Grid.ofRows
private theorem box30204_7_gram4_run64_eq : (box30204_7_gram4_run32.bind (run row30204Orientation.signs 19 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231)) = box30204_7_gram4_run64 := by decide +kernel

private theorem box30204_7_gram4_run : box30204_7_gram2_right.bind (run row30204Orientation.signs 83 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210b2a8b0a8608797a69084326476a37693a0834263a06340632143804387a28230423032a7608793a6a8949864a364826432648763426340638743864380434230) = box30204_7_gram4_run64 :=
  run_from_eq row30204Orientation.signs 32 51 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210b2a8b0a8608797a69084326476a37693a0834263a06340632143804387a28230423032a7608793a6a8949864a364826432648763426340638743864380434230 box30204_7_gram4_run0_eq (run_from_eq row30204Orientation.signs 32 19 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210 box30204_7_gram4_run32_eq (box30204_7_gram4_run64_eq))

def box30204_7_gram4 : Tree 12 := .close 83 0x804140314021213081b932a7a29672b5b17591842184926482647193b783426387a2b3914231b7a08230312081b932a7a296b17592643264719370939243914381432143b0a29072b7a031204210b0a89264a06370634063214390436043b0a2403131204210b2a8b0a8608797a69084326476a37693a0834263a06340632143804387a28230423032a7608793a6a8949864a364826432648763426340638743864380434230
private theorem box30204_7_gram4_checked : box30204_7_gram4.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram2_right = true :=
  Tree.checkToFrom_close_eq box30204_7_gram4_run (by decide +kernel)

def box30204_7_gram2 : Tree 12 := .split 16 0x6072407240314230312074a676a376937493426321534031312032a793a6a364 3 4 (36986439878015) box30204_7_gram3 box30204_7_gram4
private theorem box30204_7_gram2_checked : box30204_7_gram2.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram1_left = true :=
  Tree.checkToFrom_split_eq box30204_7_gram2_run box30204_7_gram2_left_eq box30204_7_gram2_right_eq box30204_7_gram3_checked box30204_7_gram4_checked

private def box30204_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram1_right.bind (run row30204Orientation.signs 1 0xa072))).map Grid.toRows)
private def box30204_7_gram5_run0 : Option (Grid 12) := box30204_7_gram5_run0Rows.map Grid.ofRows
private theorem box30204_7_gram5_run0_eq : (box30204_7_gram1_right.bind (run row30204Orientation.signs 1 0xa072)) = box30204_7_gram5_run0 := by decide +kernel

private theorem box30204_7_gram5_run : box30204_7_gram1_right.bind (run row30204Orientation.signs 1 0xa072) = box30204_7_gram5_run0 :=
  box30204_7_gram5_run0_eq

private def box30204_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram5_run0 0 0 3 4 (66497250837861) false).map Grid.toRows)
private def box30204_7_gram5_left : Option (Grid 12) := box30204_7_gram5_leftRows.map Grid.ofRows
private theorem box30204_7_gram5_left_eq : splitChild? row30204Orientation.signs box30204_7_gram5_run0 0 0 3 4 (66497250837861) false = box30204_7_gram5_left := by decide +kernel

private def box30204_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram5_run0 0 0 3 4 (66497250837861) true).map Grid.toRows)
private def box30204_7_gram5_right : Option (Grid 12) := box30204_7_gram5_rightRows.map Grid.ofRows
private theorem box30204_7_gram5_right_eq : splitChild? row30204Orientation.signs box30204_7_gram5_run0 0 0 3 4 (66497250837861) true = box30204_7_gram5_right := by decide +kernel

private def box30204_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram5_left.bind (run row30204Orientation.signs 32 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164a193614380434031314082307493a06340638043607297a674a64076ba94b69476a376937493b083a083b4a8b49832a793a6a894b3949864a364936486438043))).map Grid.toRows)
private def box30204_7_gram6_run0 : Option (Grid 12) := box30204_7_gram6_run0Rows.map Grid.ofRows
private theorem box30204_7_gram6_run0_eq : (box30204_7_gram5_left.bind (run row30204Orientation.signs 32 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164a193614380434031314082307493a06340638043607297a674a64076ba94b69476a376937493b083a083b4a8b49832a793a6a894b3949864a364936486438043)) = box30204_7_gram6_run0 := by decide +kernel

private def box30204_7_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram6_run0.bind (run row30204Orientation.signs 32 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164))).map Grid.toRows)
private def box30204_7_gram6_run32 : Option (Grid 12) := box30204_7_gram6_run32Rows.map Grid.ofRows
private theorem box30204_7_gram6_run32_eq : (box30204_7_gram6_run0.bind (run row30204Orientation.signs 32 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164)) = box30204_7_gram6_run32 := by decide +kernel

private def box30204_7_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram6_run32.bind (run row30204Orientation.signs 32 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031))).map Grid.toRows)
private def box30204_7_gram6_run64 : Option (Grid 12) := box30204_7_gram6_run64Rows.map Grid.ofRows
private theorem box30204_7_gram6_run64_eq : (box30204_7_gram6_run32.bind (run row30204Orientation.signs 32 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031)) = box30204_7_gram6_run64 := by decide +kernel

private theorem box30204_7_gram6_run : box30204_7_gram5_left.bind (run row30204Orientation.signs 96 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164a193614380434031314082307493a06340638043607297a674a64076ba94b69476a376937493b083a083b4a8b49832a793a6a894b3949864a364936486438043) = box30204_7_gram6_run64 :=
  run_from_eq row30204Orientation.signs 32 64 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164a193614380434031314082307493a06340638043607297a674a64076ba94b69476a376937493b083a083b4a8b49832a793a6a894b3949864a364936486438043 box30204_7_gram6_run0_eq (run_from_eq row30204Orientation.signs 32 32 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164 box30204_7_gram6_run32_eq (box30204_7_gram6_run64_eq))

private def box30204_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram6_run64 0 0 3 4 (59119548097899) false).map Grid.toRows)
private def box30204_7_gram6_left : Option (Grid 12) := box30204_7_gram6_leftRows.map Grid.ofRows
private theorem box30204_7_gram6_left_eq : splitChild? row30204Orientation.signs box30204_7_gram6_run64 0 0 3 4 (59119548097899) false = box30204_7_gram6_left := by decide +kernel

private def box30204_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram6_run64 0 0 3 4 (59119548097899) true).map Grid.toRows)
private def box30204_7_gram6_right : Option (Grid 12) := box30204_7_gram6_rightRows.map Grid.ofRows
private theorem box30204_7_gram6_right_eq : splitChild? row30204Orientation.signs box30204_7_gram6_run64 0 0 3 4 (59119548097899) true = box30204_7_gram6_right := by decide +kernel

private def box30204_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram6_left.bind (run row30204Orientation.signs 24 0x91b8b175918471938143b7a0319081b9ba9893a6a894918490849864a3647093a06340638643904380436043b0a290b1))).map Grid.toRows)
private def box30204_7_gram7_run0 : Option (Grid 12) := box30204_7_gram7_run0Rows.map Grid.ofRows
private theorem box30204_7_gram7_run0_eq : (box30204_7_gram6_left.bind (run row30204Orientation.signs 24 0x91b8b175918471938143b7a0319081b9ba9893a6a894918490849864a3647093a06340638643904380436043b0a290b1)) = box30204_7_gram7_run0 := by decide +kernel

private theorem box30204_7_gram7_run : box30204_7_gram6_left.bind (run row30204Orientation.signs 24 0x91b8b175918471938143b7a0319081b9ba9893a6a894918490849864a3647093a06340638643904380436043b0a290b1) = box30204_7_gram7_run0 :=
  box30204_7_gram7_run0_eq

def box30204_7_gram7 : Tree 12 := .close 24 0x91b8b175918471938143b7a0319081b9ba9893a6a894918490849864a3647093a06340638643904380436043b0a290b1
private theorem box30204_7_gram7_checked : box30204_7_gram7.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box30204_7_gram7_run (by decide +kernel)

private def box30204_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram6_right.bind (run row30204Orientation.signs 32 0x109771b5b1a491849084a164816497a3b7937193709361439043b3918041b7a0312081b9b3a8b0a8ba98b49832a797a693a6a286218672b5b175a894b3849184618431849864a364719370934063864376438143614390438043b0a24031b7a03190))).map Grid.toRows)
private def box30204_7_gram8_run0 : Option (Grid 12) := box30204_7_gram8_run0Rows.map Grid.ofRows
private theorem box30204_7_gram8_run0_eq : (box30204_7_gram6_right.bind (run row30204Orientation.signs 32 0x109771b5b1a491849084a164816497a3b7937193709361439043b3918041b7a0312081b9b3a8b0a8ba98b49832a797a693a6a286218672b5b175a894b3849184618431849864a364719370934063864376438143614390438043b0a24031b7a03190)) = box30204_7_gram8_run0 := by decide +kernel

private def box30204_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram8_run0.bind (run row30204Orientation.signs 17 0x109771b5b1a491849084a164816497a3b7937193709361439043b3918041b7a03120))).map Grid.toRows)
private def box30204_7_gram8_run32 : Option (Grid 12) := box30204_7_gram8_run32Rows.map Grid.ofRows
private theorem box30204_7_gram8_run32_eq : (box30204_7_gram8_run0.bind (run row30204Orientation.signs 17 0x109771b5b1a491849084a164816497a3b7937193709361439043b3918041b7a03120)) = box30204_7_gram8_run32 := by decide +kernel

private theorem box30204_7_gram8_run : box30204_7_gram6_right.bind (run row30204Orientation.signs 49 0x109771b5b1a491849084a164816497a3b7937193709361439043b3918041b7a0312081b9b3a8b0a8ba98b49832a797a693a6a286218672b5b175a894b3849184618431849864a364719370934063864376438143614390438043b0a24031b7a03190) = box30204_7_gram8_run32 :=
  run_from_eq row30204Orientation.signs 32 17 0x109771b5b1a491849084a164816497a3b7937193709361439043b3918041b7a0312081b9b3a8b0a8ba98b49832a797a693a6a286218672b5b175a894b3849184618431849864a364719370934063864376438143614390438043b0a24031b7a03190 box30204_7_gram8_run0_eq (box30204_7_gram8_run32_eq)

def box30204_7_gram8 : Tree 12 := .close 49 0x109771b5b1a491849084a164816497a3b7937193709361439043b3918041b7a0312081b9b3a8b0a8ba98b49832a797a693a6a286218672b5b175a894b3849184618431849864a364719370934063864376438143614390438043b0a24031b7a03190
private theorem box30204_7_gram8_checked : box30204_7_gram8.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box30204_7_gram8_run (by decide +kernel)

def box30204_7_gram6 : Tree 12 := .split 96 0x82ba81b9918481b9b2a87093a063914381436043b0a290b1403182a03190b0a89084a0639143904380436043b0a2403131909084906340638043604360b14031b0a8a193a06340639143614360b13190914361433190b0a8907690849074a0634063914360b14031312021bab2a8a16461438230312021bab2a8b0a89084a164a193614380434031314082307493a06340638043607297a674a64076ba94b69476a376937493b083a083b4a8b49832a793a6a894b3949864a364936486438043 3 4 (59119548097899) box30204_7_gram7 box30204_7_gram8
private theorem box30204_7_gram6_checked : box30204_7_gram6.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box30204_7_gram6_run box30204_7_gram6_left_eq box30204_7_gram6_right_eq box30204_7_gram7_checked box30204_7_gram8_checked

private def box30204_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram5_right.bind (run row30204Orientation.signs 32 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6428661b4ba94b69476a3b2a380a3b0834263a0636072823082ba81b961b9b6a8b4a8b3a8ba98b49832a793a65486a894b3849864a36432648643764365438043))).map Grid.toRows)
private def box30204_7_gram9_run0 : Option (Grid 12) := box30204_7_gram9_run0Rows.map Grid.ofRows
private theorem box30204_7_gram9_run0_eq : (box30204_7_gram5_right.bind (run row30204Orientation.signs 32 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6428661b4ba94b69476a3b2a380a3b0834263a0636072823082ba81b961b9b6a8b4a8b3a8ba98b49832a793a65486a894b3849864a36432648643764365438043)) = box30204_7_gram9_run0 := by decide +kernel

private def box30204_7_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram9_run0.bind (run row30204Orientation.signs 32 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6))).map Grid.toRows)
private def box30204_7_gram9_run32 : Option (Grid 12) := box30204_7_gram9_run32Rows.map Grid.ofRows
private theorem box30204_7_gram9_run32_eq : (box30204_7_gram9_run0.bind (run row30204Orientation.signs 32 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6)) = box30204_7_gram9_run32 := by decide +kernel

private def box30204_7_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram9_run32.bind (run row30204Orientation.signs 32 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a84286918461843264814361432143))).map Grid.toRows)
private def box30204_7_gram9_run64 : Option (Grid 12) := box30204_7_gram9_run64Rows.map Grid.ofRows
private theorem box30204_7_gram9_run64_eq : (box30204_7_gram9_run32.bind (run row30204Orientation.signs 32 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a84286918461843264814361432143)) = box30204_7_gram9_run64 := by decide +kernel

private def box30204_7_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram9_run64.bind (run row30204Orientation.signs 18 0x91b8b165918481646542b691546142614231613021303120321081b92186918461843184))).map Grid.toRows)
private def box30204_7_gram9_run96 : Option (Grid 12) := box30204_7_gram9_run96Rows.map Grid.ofRows
private theorem box30204_7_gram9_run96_eq : (box30204_7_gram9_run64.bind (run row30204Orientation.signs 18 0x91b8b165918481646542b691546142614231613021303120321081b92186918461843184)) = box30204_7_gram9_run96 := by decide +kernel

private theorem box30204_7_gram9_run : box30204_7_gram5_right.bind (run row30204Orientation.signs 114 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6428661b4ba94b69476a3b2a380a3b0834263a0636072823082ba81b961b9b6a8b4a8b3a8ba98b49832a793a65486a894b3849864a36432648643764365438043) = box30204_7_gram9_run96 :=
  run_from_eq row30204Orientation.signs 32 82 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6428661b4ba94b69476a3b2a380a3b0834263a0636072823082ba81b961b9b6a8b4a8b3a8ba98b49832a793a65486a894b3849864a36432648643764365438043 box30204_7_gram9_run0_eq (run_from_eq row30204Orientation.signs 32 50 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6 box30204_7_gram9_run32_eq (run_from_eq row30204Orientation.signs 32 18 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a84286918461843264814361432143 box30204_7_gram9_run64_eq (box30204_7_gram9_run96_eq)))

def box30204_7_gram9 : Tree 12 := .close 114 0x91b8b165918481646542b691546142614231613021303120321081b9218691846184318481436143604360b140316130312081b9b0a821869184618431843264a063406381436143b0a260b1312082ba81b9b2a8b0a842869184618432648143614321438230312082ba21ba81b9b2a8428691843264a19381438043b0628230312082ba21bab2a842863264a16480a3a193a0634063607240728230312082ba21ba74a6428661b4ba94b69476a3b2a380a3b0834263a0636072823082ba81b961b9b6a8b4a8b3a8ba98b49832a793a65486a894b3849864a36432648643764365438043
private theorem box30204_7_gram9_checked : box30204_7_gram9.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box30204_7_gram9_run (by decide +kernel)

def box30204_7_gram5 : Tree 12 := .split 1 0xa072 3 4 (66497250837861) box30204_7_gram6 box30204_7_gram9
private theorem box30204_7_gram5_checked : box30204_7_gram5.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box30204_7_gram5_run box30204_7_gram5_left_eq box30204_7_gram5_right_eq box30204_7_gram6_checked box30204_7_gram9_checked

def box30204_7_gram1 : Tree 12 := .split 2 0x2153a394 3 4 (51741845357938) box30204_7_gram2 box30204_7_gram5
private theorem box30204_7_gram1_checked : box30204_7_gram1.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box30204_7_gram1_run box30204_7_gram1_left_eq box30204_7_gram1_right_eq box30204_7_gram2_checked box30204_7_gram5_checked

private def box30204_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram0_right.bind (run row30204Orientation.signs 1 0xb384))).map Grid.toRows)
private def box30204_7_gram10_run0 : Option (Grid 12) := box30204_7_gram10_run0Rows.map Grid.ofRows
private theorem box30204_7_gram10_run0_eq : (box30204_7_gram0_right.bind (run row30204Orientation.signs 1 0xb384)) = box30204_7_gram10_run0 := by decide +kernel

private theorem box30204_7_gram10_run : box30204_7_gram0_right.bind (run row30204Orientation.signs 1 0xb384) = box30204_7_gram10_run0 :=
  box30204_7_gram10_run0_eq

private def box30204_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram10_run0 0 0 3 4 (110763467277630) false).map Grid.toRows)
private def box30204_7_gram10_left : Option (Grid 12) := box30204_7_gram10_leftRows.map Grid.ofRows
private theorem box30204_7_gram10_left_eq : splitChild? row30204Orientation.signs box30204_7_gram10_run0 0 0 3 4 (110763467277630) false = box30204_7_gram10_left := by decide +kernel

private def box30204_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram10_run0 0 0 3 4 (110763467277630) true).map Grid.toRows)
private def box30204_7_gram10_right : Option (Grid 12) := box30204_7_gram10_rightRows.map Grid.ofRows
private theorem box30204_7_gram10_right_eq : splitChild? row30204Orientation.signs box30204_7_gram10_run0 0 0 3 4 (110763467277630) true = box30204_7_gram10_right := by decide +kernel

private def box30204_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram10_left.bind (run row30204Orientation.signs 10 0xb2a3407282bab3a84263215332a7a36432647493))).map Grid.toRows)
private def box30204_7_gram11_run0 : Option (Grid 12) := box30204_7_gram11_run0Rows.map Grid.ofRows
private theorem box30204_7_gram11_run0_eq : (box30204_7_gram10_left.bind (run row30204Orientation.signs 10 0xb2a3407282bab3a84263215332a7a36432647493)) = box30204_7_gram11_run0 := by decide +kernel

private theorem box30204_7_gram11_run : box30204_7_gram10_left.bind (run row30204Orientation.signs 10 0xb2a3407282bab3a84263215332a7a36432647493) = box30204_7_gram11_run0 :=
  box30204_7_gram11_run0_eq

private def box30204_7_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram11_run0 0 0 3 4 (96008061797707) false).map Grid.toRows)
private def box30204_7_gram11_left : Option (Grid 12) := box30204_7_gram11_leftRows.map Grid.ofRows
private theorem box30204_7_gram11_left_eq : splitChild? row30204Orientation.signs box30204_7_gram11_run0 0 0 3 4 (96008061797707) false = box30204_7_gram11_left := by decide +kernel

private def box30204_7_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30204Orientation.signs box30204_7_gram11_run0 0 0 3 4 (96008061797707) true).map Grid.toRows)
private def box30204_7_gram11_right : Option (Grid 12) := box30204_7_gram11_rightRows.map Grid.ofRows
private theorem box30204_7_gram11_right_eq : splitChild? row30204Orientation.signs box30204_7_gram11_run0 0 0 3 4 (96008061797707) true = box30204_7_gram11_right := by decide +kernel

private def box30204_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram11_left.bind (run row30204Orientation.signs 32 0x43212130312032104286218661b431b4b6946184326482a381438230312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a8949864a3643264826386438043))).map Grid.toRows)
private def box30204_7_gram12_run0 : Option (Grid 12) := box30204_7_gram12_run0Rows.map Grid.ofRows
private theorem box30204_7_gram12_run0_eq : (box30204_7_gram11_left.bind (run row30204Orientation.signs 32 0x43212130312032104286218661b431b4b6946184326482a381438230312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a8949864a3643264826386438043)) = box30204_7_gram12_run0 := by decide +kernel

private theorem box30204_7_gram12_run : box30204_7_gram11_left.bind (run row30204Orientation.signs 32 0x43212130312032104286218661b431b4b6946184326482a381438230312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a8949864a3643264826386438043) = box30204_7_gram12_run0 :=
  box30204_7_gram12_run0_eq

def box30204_7_gram12 : Tree 12 := .close 32 0x43212130312032104286218661b431b4b6946184326482a381438230312082ba81b931b9b6a8b4a8b3a8ba98b49893a64286a8949864a3643264826386438043
private theorem box30204_7_gram12_checked : box30204_7_gram12.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram11_left = true :=
  Tree.checkToFrom_close_eq box30204_7_gram12_run (by decide +kernel)

private def box30204_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram11_right.bind (run row30204Orientation.signs 24 0x3184816231424231823061302130312082ba61b931b9b6a8b3a8ba9832a74286a8949864a36493643264826386438043))).map Grid.toRows)
private def box30204_7_gram13_run0 : Option (Grid 12) := box30204_7_gram13_run0Rows.map Grid.ofRows
private theorem box30204_7_gram13_run0_eq : (box30204_7_gram11_right.bind (run row30204Orientation.signs 24 0x3184816231424231823061302130312082ba61b931b9b6a8b3a8ba9832a74286a8949864a36493643264826386438043)) = box30204_7_gram13_run0 := by decide +kernel

private theorem box30204_7_gram13_run : box30204_7_gram11_right.bind (run row30204Orientation.signs 24 0x3184816231424231823061302130312082ba61b931b9b6a8b3a8ba9832a74286a8949864a36493643264826386438043) = box30204_7_gram13_run0 :=
  box30204_7_gram13_run0_eq

def box30204_7_gram13 : Tree 12 := .close 24 0x3184816231424231823061302130312082ba61b931b9b6a8b3a8ba9832a74286a8949864a36493643264826386438043
private theorem box30204_7_gram13_checked : box30204_7_gram13.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram11_right = true :=
  Tree.checkToFrom_close_eq box30204_7_gram13_run (by decide +kernel)

def box30204_7_gram11 : Tree 12 := .split 10 0xb2a3407282bab3a84263215332a7a36432647493 3 4 (96008061797707) box30204_7_gram12 box30204_7_gram13
private theorem box30204_7_gram11_checked : box30204_7_gram11.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram10_left = true :=
  Tree.checkToFrom_split_eq box30204_7_gram11_run box30204_7_gram11_left_eq box30204_7_gram11_right_eq box30204_7_gram12_checked box30204_7_gram13_checked

private def box30204_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30204_7_gram10_right.bind (run row30204Orientation.signs 12 0x956495b365735463b3a853a793a6a564a364536454637643))).map Grid.toRows)
private def box30204_7_gram14_run0 : Option (Grid 12) := box30204_7_gram14_run0Rows.map Grid.ofRows
private theorem box30204_7_gram14_run0_eq : (box30204_7_gram10_right.bind (run row30204Orientation.signs 12 0x956495b365735463b3a853a793a6a564a364536454637643)) = box30204_7_gram14_run0 := by decide +kernel

private theorem box30204_7_gram14_run : box30204_7_gram10_right.bind (run row30204Orientation.signs 12 0x956495b365735463b3a853a793a6a564a364536454637643) = box30204_7_gram14_run0 :=
  box30204_7_gram14_run0_eq

def box30204_7_gram14 : Tree 12 := .close 12 0x956495b365735463b3a853a793a6a564a364536454637643
private theorem box30204_7_gram14_checked : box30204_7_gram14.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box30204_7_gram14_run (by decide +kernel)

def box30204_7_gram10 : Tree 12 := .split 1 0xb384 3 4 (110763467277630) box30204_7_gram11 box30204_7_gram14
private theorem box30204_7_gram10_checked : box30204_7_gram10.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box30204_7_gram10_run box30204_7_gram10_left_eq box30204_7_gram10_right_eq box30204_7_gram11_checked box30204_7_gram14_checked

def box30204_7_gram0 : Tree 12 := .split 9 0xb4a8a8949864a397439798a682a642a66194 3 4 (81252656317784) box30204_7_gram1 box30204_7_gram10
private theorem box30204_7_gram0_checked : box30204_7_gram0.checkToFrom row30204Orientation.signs (fun _ => false) box30204_7_start = true :=
  Tree.checkToFrom_split_eq box30204_7_gram0_run box30204_7_gram0_left_eq box30204_7_gram0_right_eq box30204_7_gram1_checked box30204_7_gram10_checked

def box30204_7 : CoherenceTree 12 := .box box30204_7_gram0

theorem box30204_7_checked : box30204_7.withAngles row30204Pattern row30204Orientation.signs row30204Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30204Pattern) (s := row30204Orientation.signs) (cuts := row30204Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box30204_7_gram0)
    box30204_7_start_eq box30204_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
