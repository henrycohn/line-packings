module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21945Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21945 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21945_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21945Pattern row21945Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box21945_0_start : Option (Grid 12) := box21945_0_startRows.map Grid.ofRows
private theorem box21945_0_start_eq : (some (angleStart row21945Pattern row21945Cuts (203787883138514, 205265626766245))) = box21945_0_start := by decide +kernel

private def box21945_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_start.bind (run row21945Orientation.signs 5 0x2130a264a06470648531))).map Grid.toRows)
private def box21945_0_gram0_run0 : Option (Grid 12) := box21945_0_gram0_run0Rows.map Grid.ofRows
private theorem box21945_0_gram0_run0_eq : (box21945_0_start.bind (run row21945Orientation.signs 5 0x2130a264a06470648531)) = box21945_0_gram0_run0 := by decide +kernel

private theorem box21945_0_gram0_run : box21945_0_start.bind (run row21945Orientation.signs 5 0x2130a264a06470648531) = box21945_0_gram0_run0 :=
  box21945_0_gram0_run0_eq

private def box21945_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_0_gram0_run0 0 0 1 2 (79040715588893) false).map Grid.toRows)
private def box21945_0_gram0_left : Option (Grid 12) := box21945_0_gram0_leftRows.map Grid.ofRows
private theorem box21945_0_gram0_left_eq : splitChild? row21945Orientation.signs box21945_0_gram0_run0 0 0 1 2 (79040715588893) false = box21945_0_gram0_left := by decide +kernel

private def box21945_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_0_gram0_run0 0 0 1 2 (79040715588893) true).map Grid.toRows)
private def box21945_0_gram0_right : Option (Grid 12) := box21945_0_gram0_rightRows.map Grid.ofRows
private theorem box21945_0_gram0_right_eq : splitChild? row21945Orientation.signs box21945_0_gram0_run0 0 0 1 2 (79040715588893) true = box21945_0_gram0_right := by decide +kernel

private def box21945_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram0_left.bind (run row21945Orientation.signs 32 0xa586a1867164a1549043607261427042853254328271435140516541532143219460324085a6a586716421539043614285325432827143514051654194603240716421539043614254324351405153214321946032402153607254324051324054324051532143215021215370425432803253214321215361723251))).map Grid.toRows)
private def box21945_0_gram1_run0 : Option (Grid 12) := box21945_0_gram1_run0Rows.map Grid.ofRows
private theorem box21945_0_gram1_run0_eq : (box21945_0_gram0_left.bind (run row21945Orientation.signs 32 0xa586a1867164a1549043607261427042853254328271435140516541532143219460324085a6a586716421539043614285325432827143514051654194603240716421539043614254324351405153214321946032402153607254324051324054324051532143215021215370425432803253214321215361723251)) = box21945_0_gram1_run0 := by decide +kernel

private def box21945_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram1_run0.bind (run row21945Orientation.signs 30 0xa586a1867164a1549043607261427042853254328271435140516541532143219460324085a6a5867164215390436142853254328271435140516541))).map Grid.toRows)
private def box21945_0_gram1_run32 : Option (Grid 12) := box21945_0_gram1_run32Rows.map Grid.ofRows
private theorem box21945_0_gram1_run32_eq : (box21945_0_gram1_run0.bind (run row21945Orientation.signs 30 0xa586a1867164a1549043607261427042853254328271435140516541532143219460324085a6a5867164215390436142853254328271435140516541)) = box21945_0_gram1_run32 := by decide +kernel

private theorem box21945_0_gram1_run : box21945_0_gram0_left.bind (run row21945Orientation.signs 62 0xa586a1867164a1549043607261427042853254328271435140516541532143219460324085a6a586716421539043614285325432827143514051654194603240716421539043614254324351405153214321946032402153607254324051324054324051532143215021215370425432803253214321215361723251) = box21945_0_gram1_run32 :=
  run_from_eq row21945Orientation.signs 32 30 0xa586a1867164a1549043607261427042853254328271435140516541532143219460324085a6a586716421539043614285325432827143514051654194603240716421539043614254324351405153214321946032402153607254324051324054324051532143215021215370425432803253214321215361723251 box21945_0_gram1_run0_eq (box21945_0_gram1_run32_eq)

private def box21945_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_0_gram1_run32 0 0 1 2 (58753641864508) false).map Grid.toRows)
private def box21945_0_gram1_left : Option (Grid 12) := box21945_0_gram1_leftRows.map Grid.ofRows
private theorem box21945_0_gram1_left_eq : splitChild? row21945Orientation.signs box21945_0_gram1_run32 0 0 1 2 (58753641864508) false = box21945_0_gram1_left := by decide +kernel

private def box21945_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_0_gram1_run32 0 0 1 2 (58753641864508) true).map Grid.toRows)
private def box21945_0_gram1_right : Option (Grid 12) := box21945_0_gram1_rightRows.map Grid.ofRows
private theorem box21945_0_gram1_right_eq : splitChild? row21945Orientation.signs box21945_0_gram1_run32 0 0 1 2 (58753641864508) true = box21945_0_gram1_right := by decide +kernel

private def box21945_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram1_left.bind (run row21945Orientation.signs 32 0xb0a4b054a054b493b352b0525432b2a1a28182714051a2415421532143215021402194602150a586a186a086b4a5b1a57164a154805390436142853254328132803282714351325140516541543154215321432150219460))).map Grid.toRows)
private def box21945_0_gram2_run0 : Option (Grid 12) := box21945_0_gram2_run0Rows.map Grid.ofRows
private theorem box21945_0_gram2_run0_eq : (box21945_0_gram1_left.bind (run row21945Orientation.signs 32 0xb0a4b054a054b493b352b0525432b2a1a28182714051a2415421532143215021402194602150a586a186a086b4a5b1a57164a154805390436142853254328132803282714351325140516541543154215321432150219460)) = box21945_0_gram2_run0 := by decide +kernel

private def box21945_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram2_run0.bind (run row21945Orientation.signs 12 0xb0a4b054a054b493b352b0525432b2a1a28182714051a241))).map Grid.toRows)
private def box21945_0_gram2_run32 : Option (Grid 12) := box21945_0_gram2_run32Rows.map Grid.ofRows
private theorem box21945_0_gram2_run32_eq : (box21945_0_gram2_run0.bind (run row21945Orientation.signs 12 0xb0a4b054a054b493b352b0525432b2a1a28182714051a241)) = box21945_0_gram2_run32 := by decide +kernel

private theorem box21945_0_gram2_run : box21945_0_gram1_left.bind (run row21945Orientation.signs 44 0xb0a4b054a054b493b352b0525432b2a1a28182714051a2415421532143215021402194602150a586a186a086b4a5b1a57164a154805390436142853254328132803282714351325140516541543154215321432150219460) = box21945_0_gram2_run32 :=
  run_from_eq row21945Orientation.signs 32 12 0xb0a4b054a054b493b352b0525432b2a1a28182714051a2415421532143215021402194602150a586a186a086b4a5b1a57164a154805390436142853254328132803282714351325140516541543154215321432150219460 box21945_0_gram2_run0_eq (box21945_0_gram2_run32_eq)

def box21945_0_gram2 : Tree 12 := .close 44 0xb0a4b054a054b493b352b0525432b2a1a28182714051a2415421532143215021402194602150a586a186a086b4a5b1a57164a154805390436142853254328132803282714351325140516541543154215321432150219460
private theorem box21945_0_gram2_checked : box21945_0_gram2.checkToFrom row21945Orientation.signs (fun _ => false) box21945_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box21945_0_gram2_run (by decide +kernel)

private def box21945_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram1_right.bind (run row21945Orientation.signs 32 0xa9b595439460a94095baa5b9a586a9b5a0659543904385328271405165419460a940951085a6a586a086a06571649143904360726142704285325432a051405165415421532143218021502194603210))).map Grid.toRows)
private def box21945_0_gram3_run0 : Option (Grid 12) := box21945_0_gram3_run0Rows.map Grid.ofRows
private theorem box21945_0_gram3_run0_eq : (box21945_0_gram1_right.bind (run row21945Orientation.signs 32 0xa9b595439460a94095baa5b9a586a9b5a0659543904385328271405165419460a940951085a6a586a086a06571649143904360726142704285325432a051405165415421532143218021502194603210)) = box21945_0_gram3_run0 := by decide +kernel

private def box21945_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram3_run0.bind (run row21945Orientation.signs 8 0xa9b595439460a94095baa5b9a586a9b5))).map Grid.toRows)
private def box21945_0_gram3_run32 : Option (Grid 12) := box21945_0_gram3_run32Rows.map Grid.ofRows
private theorem box21945_0_gram3_run32_eq : (box21945_0_gram3_run0.bind (run row21945Orientation.signs 8 0xa9b595439460a94095baa5b9a586a9b5)) = box21945_0_gram3_run32 := by decide +kernel

private theorem box21945_0_gram3_run : box21945_0_gram1_right.bind (run row21945Orientation.signs 40 0xa9b595439460a94095baa5b9a586a9b5a0659543904385328271405165419460a940951085a6a586a086a06571649143904360726142704285325432a051405165415421532143218021502194603210) = box21945_0_gram3_run32 :=
  run_from_eq row21945Orientation.signs 32 8 0xa9b595439460a94095baa5b9a586a9b5a0659543904385328271405165419460a940951085a6a586a086a06571649143904360726142704285325432a051405165415421532143218021502194603210 box21945_0_gram3_run0_eq (box21945_0_gram3_run32_eq)

def box21945_0_gram3 : Tree 12 := .close 40 0xa9b595439460a94095baa5b9a586a9b5a0659543904385328271405165419460a940951085a6a586a086a06571649143904360726142704285325432a051405165415421532143218021502194603210
private theorem box21945_0_gram3_checked : box21945_0_gram3.checkToFrom row21945Orientation.signs (fun _ => false) box21945_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box21945_0_gram3_run (by decide +kernel)

def box21945_0_gram1 : Tree 12 := .split 62 0xa586a1867164a1549043607261427042853254328271435140516541532143219460324085a6a586716421539043614285325432827143514051654194603240716421539043614254324351405153214321946032402153607254324051324054324051532143215021215370425432803253214321215361723251 1 2 (58753641864508) box21945_0_gram2 box21945_0_gram3
private theorem box21945_0_gram1_checked : box21945_0_gram1.checkToFrom row21945Orientation.signs (fun _ => false) box21945_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box21945_0_gram1_run box21945_0_gram1_left_eq box21945_0_gram1_right_eq box21945_0_gram2_checked box21945_0_gram3_checked

private def box21945_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram0_right.bind (run row21945Orientation.signs 32 0x82719460a9402130321085a6a586a186a0867164a15460726542614270425432857153714051542143218021502194602130321073428271405154214321502121303210716461425432213032106172607271427042803221303210))).map Grid.toRows)
private def box21945_0_gram4_run0 : Option (Grid 12) := box21945_0_gram4_run0Rows.map Grid.ofRows
private theorem box21945_0_gram4_run0_eq : (box21945_0_gram0_right.bind (run row21945Orientation.signs 32 0x82719460a9402130321085a6a586a186a0867164a15460726542614270425432857153714051542143218021502194602130321073428271405154214321502121303210716461425432213032106172607271427042803221303210)) = box21945_0_gram4_run0 := by decide +kernel

private def box21945_0_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram4_run0.bind (run row21945Orientation.signs 14 0x82719460a9402130321085a6a586a186a0867164a154607265426142))).map Grid.toRows)
private def box21945_0_gram4_run32 : Option (Grid 12) := box21945_0_gram4_run32Rows.map Grid.ofRows
private theorem box21945_0_gram4_run32_eq : (box21945_0_gram4_run0.bind (run row21945Orientation.signs 14 0x82719460a9402130321085a6a586a186a0867164a154607265426142)) = box21945_0_gram4_run32 := by decide +kernel

private theorem box21945_0_gram4_run : box21945_0_gram0_right.bind (run row21945Orientation.signs 46 0x82719460a9402130321085a6a586a186a0867164a15460726542614270425432857153714051542143218021502194602130321073428271405154214321502121303210716461425432213032106172607271427042803221303210) = box21945_0_gram4_run32 :=
  run_from_eq row21945Orientation.signs 32 14 0x82719460a9402130321085a6a586a186a0867164a15460726542614270425432857153714051542143218021502194602130321073428271405154214321502121303210716461425432213032106172607271427042803221303210 box21945_0_gram4_run0_eq (box21945_0_gram4_run32_eq)

private def box21945_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_0_gram4_run32 0 0 1 2 (91344675942426) false).map Grid.toRows)
private def box21945_0_gram4_left : Option (Grid 12) := box21945_0_gram4_leftRows.map Grid.ofRows
private theorem box21945_0_gram4_left_eq : splitChild? row21945Orientation.signs box21945_0_gram4_run32 0 0 1 2 (91344675942426) false = box21945_0_gram4_left := by decide +kernel

private def box21945_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21945Orientation.signs box21945_0_gram4_run32 0 0 1 2 (91344675942426) true).map Grid.toRows)
private def box21945_0_gram4_right : Option (Grid 12) := box21945_0_gram4_rightRows.map Grid.ofRows
private theorem box21945_0_gram4_right_eq : splitChild? row21945Orientation.signs box21945_0_gram4_run32 0 0 1 2 (91344675942426) true = box21945_0_gram4_right := by decide +kernel

private def box21945_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram4_left.bind (run row21945Orientation.signs 32 0x954353a243a2a382a25195baa5b9a586a186a9b59543853286718271a541954165419460a940a640a24085a6a186a086a065a1549043607265427142614270426042813282714051542153214321802150213210))).map Grid.toRows)
private def box21945_0_gram5_run0 : Option (Grid 12) := box21945_0_gram5_run0Rows.map Grid.ofRows
private theorem box21945_0_gram5_run0_eq : (box21945_0_gram4_left.bind (run row21945Orientation.signs 32 0x954353a243a2a382a25195baa5b9a586a186a9b59543853286718271a541954165419460a940a640a24085a6a186a086a065a1549043607265427142614270426042813282714051542153214321802150213210)) = box21945_0_gram5_run0 := by decide +kernel

private def box21945_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram5_run0.bind (run row21945Orientation.signs 10 0x954353a243a2a382a25195baa5b9a586a186a9b5))).map Grid.toRows)
private def box21945_0_gram5_run32 : Option (Grid 12) := box21945_0_gram5_run32Rows.map Grid.ofRows
private theorem box21945_0_gram5_run32_eq : (box21945_0_gram5_run0.bind (run row21945Orientation.signs 10 0x954353a243a2a382a25195baa5b9a586a186a9b5)) = box21945_0_gram5_run32 := by decide +kernel

private theorem box21945_0_gram5_run : box21945_0_gram4_left.bind (run row21945Orientation.signs 42 0x954353a243a2a382a25195baa5b9a586a186a9b59543853286718271a541954165419460a940a640a24085a6a186a086a065a1549043607265427142614270426042813282714051542153214321802150213210) = box21945_0_gram5_run32 :=
  run_from_eq row21945Orientation.signs 32 10 0x954353a243a2a382a25195baa5b9a586a186a9b59543853286718271a541954165419460a940a640a24085a6a186a086a065a1549043607265427142614270426042813282714051542153214321802150213210 box21945_0_gram5_run0_eq (box21945_0_gram5_run32_eq)

def box21945_0_gram5 : Tree 12 := .close 42 0x954353a243a2a382a25195baa5b9a586a186a9b59543853286718271a541954165419460a940a640a24085a6a186a086a065a1549043607265427142614270426042813282714051542153214321802150213210
private theorem box21945_0_gram5_checked : box21945_0_gram5.checkToFrom row21945Orientation.signs (fun _ => false) box21945_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box21945_0_gram5_run (by decide +kernel)

private def box21945_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram4_right.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a05495739043734260427532405154217321532143215021a9609460a640a5402130321095baa586a086a9b5a05495738073904365427342704260427532a0514051a541954185215421732153214321502121303210))).map Grid.toRows)
private def box21945_0_gram6_run0 : Option (Grid 12) := box21945_0_gram6_run0Rows.map Grid.ofRows
private theorem box21945_0_gram6_run0_eq : (box21945_0_gram4_right.bind (run row21945Orientation.signs 32 0x40a990a6a096a9b5a05495739043734260427532405154217321532143215021a9609460a640a5402130321095baa586a086a9b5a05495738073904365427342704260427532a0514051a541954185215421732153214321502121303210)) = box21945_0_gram6_run0 := by decide +kernel

private def box21945_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21945_0_gram6_run0.bind (run row21945Orientation.signs 15 0x40a990a6a096a9b5a0549573904373426042753240515421732153214321))).map Grid.toRows)
private def box21945_0_gram6_run32 : Option (Grid 12) := box21945_0_gram6_run32Rows.map Grid.ofRows
private theorem box21945_0_gram6_run32_eq : (box21945_0_gram6_run0.bind (run row21945Orientation.signs 15 0x40a990a6a096a9b5a0549573904373426042753240515421732153214321)) = box21945_0_gram6_run32 := by decide +kernel

private theorem box21945_0_gram6_run : box21945_0_gram4_right.bind (run row21945Orientation.signs 47 0x40a990a6a096a9b5a05495739043734260427532405154217321532143215021a9609460a640a5402130321095baa586a086a9b5a05495738073904365427342704260427532a0514051a541954185215421732153214321502121303210) = box21945_0_gram6_run32 :=
  run_from_eq row21945Orientation.signs 32 15 0x40a990a6a096a9b5a05495739043734260427532405154217321532143215021a9609460a640a5402130321095baa586a086a9b5a05495738073904365427342704260427532a0514051a541954185215421732153214321502121303210 box21945_0_gram6_run0_eq (box21945_0_gram6_run32_eq)

def box21945_0_gram6 : Tree 12 := .close 47 0x40a990a6a096a9b5a05495739043734260427532405154217321532143215021a9609460a640a5402130321095baa586a086a9b5a05495738073904365427342704260427532a0514051a541954185215421732153214321502121303210
private theorem box21945_0_gram6_checked : box21945_0_gram6.checkToFrom row21945Orientation.signs (fun _ => false) box21945_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box21945_0_gram6_run (by decide +kernel)

def box21945_0_gram4 : Tree 12 := .split 46 0x82719460a9402130321085a6a586a186a0867164a15460726542614270425432857153714051542143218021502194602130321073428271405154214321502121303210716461425432213032106172607271427042803221303210 1 2 (91344675942426) box21945_0_gram5 box21945_0_gram6
private theorem box21945_0_gram4_checked : box21945_0_gram4.checkToFrom row21945Orientation.signs (fun _ => false) box21945_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box21945_0_gram4_run box21945_0_gram4_left_eq box21945_0_gram4_right_eq box21945_0_gram5_checked box21945_0_gram6_checked

def box21945_0_gram0 : Tree 12 := .split 5 0x2130a264a06470648531 1 2 (79040715588893) box21945_0_gram1 box21945_0_gram4
private theorem box21945_0_gram0_checked : box21945_0_gram0.checkToFrom row21945Orientation.signs (fun _ => false) box21945_0_start = true :=
  Tree.checkToFrom_split_eq box21945_0_gram0_run box21945_0_gram0_left_eq box21945_0_gram0_right_eq box21945_0_gram1_checked box21945_0_gram4_checked

def box21945_0 : CoherenceTree 12 := .box box21945_0_gram0

theorem box21945_0_checked : box21945_0.withAngles row21945Pattern row21945Orientation.signs row21945Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21945Pattern) (s := row21945Orientation.signs) (cuts := row21945Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box21945_0_gram0)
    box21945_0_start_eq box21945_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
