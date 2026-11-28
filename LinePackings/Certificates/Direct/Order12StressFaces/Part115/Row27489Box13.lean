module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part115.Row27489Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27489 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27489_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27489Pattern row27489Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27489_13_start : Option (Grid 12) := box27489_13_startRows.map Grid.ofRows
private theorem box27489_13_start_eq : (some (angleStart row27489Pattern row27489Cuts (208590549928640, 208959985835573))) = box27489_13_start := by decide +kernel

private def box27489_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_start.bind (run row27489Orientation.signs 5 0x32107094438143902150))).map Grid.toRows)
private def box27489_13_gram0_run0 : Option (Grid 12) := box27489_13_gram0_run0Rows.map Grid.ofRows
private theorem box27489_13_gram0_run0_eq : (box27489_13_start.bind (run row27489Orientation.signs 5 0x32107094438143902150)) = box27489_13_gram0_run0 := by decide +kernel

private theorem box27489_13_gram0_run : box27489_13_start.bind (run row27489Orientation.signs 5 0x32107094438143902150) = box27489_13_gram0_run0 :=
  box27489_13_gram0_run0_eq

private def box27489_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram0_run0 0 0 1 7 (-114167814200008) false).map Grid.toRows)
private def box27489_13_gram0_left : Option (Grid 12) := box27489_13_gram0_leftRows.map Grid.ofRows
private theorem box27489_13_gram0_left_eq : splitChild? row27489Orientation.signs box27489_13_gram0_run0 0 0 1 7 (-114167814200008) false = box27489_13_gram0_left := by decide +kernel

private def box27489_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram0_run0 0 0 1 7 (-114167814200008) true).map Grid.toRows)
private def box27489_13_gram0_right : Option (Grid 12) := box27489_13_gram0_rightRows.map Grid.ofRows
private theorem box27489_13_gram0_right_eq : splitChild? row27489Orientation.signs box27489_13_gram0_run0 0 0 1 7 (-114167814200008) true = box27489_13_gram0_right := by decide +kernel

private def box27489_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram0_left.bind (run row27489Orientation.signs 14 0x321021303210a1756174502171302130a287a7818271327170417621))).map Grid.toRows)
private def box27489_13_gram1_run0 : Option (Grid 12) := box27489_13_gram1_run0Rows.map Grid.ofRows
private theorem box27489_13_gram1_run0_eq : (box27489_13_gram0_left.bind (run row27489Orientation.signs 14 0x321021303210a1756174502171302130a287a7818271327170417621)) = box27489_13_gram1_run0 := by decide +kernel

private theorem box27489_13_gram1_run : box27489_13_gram0_left.bind (run row27489Orientation.signs 14 0x321021303210a1756174502171302130a287a7818271327170417621) = box27489_13_gram1_run0 :=
  box27489_13_gram1_run0_eq

private def box27489_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram1_run0 0 0 0 7 (83749646300523) false).map Grid.toRows)
private def box27489_13_gram1_left : Option (Grid 12) := box27489_13_gram1_leftRows.map Grid.ofRows
private theorem box27489_13_gram1_left_eq : splitChild? row27489Orientation.signs box27489_13_gram1_run0 0 0 0 7 (83749646300523) false = box27489_13_gram1_left := by decide +kernel

private def box27489_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram1_run0 0 0 0 7 (83749646300523) true).map Grid.toRows)
private def box27489_13_gram1_right : Option (Grid 12) := box27489_13_gram1_rightRows.map Grid.ofRows
private theorem box27489_13_gram1_right_eq : splitChild? row27489Orientation.signs box27489_13_gram1_run0 0 0 0 7 (83749646300523) true = box27489_13_gram1_right := by decide +kernel

private def box27489_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130))).map Grid.toRows)
private def box27489_13_gram2_run0 : Option (Grid 12) := box27489_13_gram2_run0Rows.map Grid.ofRows
private theorem box27489_13_gram2_run0_eq : (box27489_13_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130)) = box27489_13_gram2_run0 := by decide +kernel

private theorem box27489_13_gram2_run : box27489_13_gram1_left.bind (run row27489Orientation.signs 5 0x95419173547173217130) = box27489_13_gram2_run0 :=
  box27489_13_gram2_run0_eq

private def box27489_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram2_run0 0 0 0 7 (55715969201425) false).map Grid.toRows)
private def box27489_13_gram2_left : Option (Grid 12) := box27489_13_gram2_leftRows.map Grid.ofRows
private theorem box27489_13_gram2_left_eq : splitChild? row27489Orientation.signs box27489_13_gram2_run0 0 0 0 7 (55715969201425) false = box27489_13_gram2_left := by decide +kernel

private def box27489_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram2_run0 0 0 0 7 (55715969201425) true).map Grid.toRows)
private def box27489_13_gram2_right : Option (Grid 12) := box27489_13_gram2_rightRows.map Grid.ofRows
private theorem box27489_13_gram2_right_eq : splitChild? row27489Orientation.signs box27489_13_gram2_run0 0 0 0 7 (55715969201425) true = box27489_13_gram2_right := by decide +kernel

private def box27489_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram2_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a2816521632153215021957054707350213032106395926595739273527390739653925365216321502153707350213073203210532150212130957350736372927032707320))).map Grid.toRows)
private def box27489_13_gram3_run0 : Option (Grid 12) := box27489_13_gram3_run0Rows.map Grid.ofRows
private theorem box27489_13_gram3_run0_eq : (box27489_13_gram2_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a2816521632153215021957054707350213032106395926595739273527390739653925365216321502153707350213073203210532150212130957350736372927032707320)) = box27489_13_gram3_run0 := by decide +kernel

private def box27489_13_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram3_run0.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a28165216321))).map Grid.toRows)
private def box27489_13_gram3_run32 : Option (Grid 12) := box27489_13_gram3_run32Rows.map Grid.ofRows
private theorem box27489_13_gram3_run32_eq : (box27489_13_gram3_run0.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a28165216321)) = box27489_13_gram3_run32 := by decide +kernel

private def box27489_13_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram3_run32.bind (run row27489Orientation.signs 20 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b66395926561747693))).map Grid.toRows)
private def box27489_13_gram3_run64 : Option (Grid 12) := box27489_13_gram3_run64Rows.map Grid.ofRows
private theorem box27489_13_gram3_run64_eq : (box27489_13_gram3_run32.bind (run row27489Orientation.signs 20 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b66395926561747693)) = box27489_13_gram3_run64 := by decide +kernel

private theorem box27489_13_gram3_run : box27489_13_gram2_left.bind (run row27489Orientation.signs 84 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a2816521632153215021957054707350213032106395926595739273527390739653925365216321502153707350213073203210532150212130957350736372927032707320) = box27489_13_gram3_run64 :=
  run_from_eq row27489Orientation.signs 32 52 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a2816521632153215021957054707350213032106395926595739273527390739653925365216321502153707350213073203210532150212130957350736372927032707320 box27489_13_gram3_run0_eq (run_from_eq row27489Orientation.signs 32 20 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a28165216321 box27489_13_gram3_run32_eq (box27489_13_gram3_run64_eq))

def box27489_13_gram3 : Tree 12 := .close 84 0x96baa6b9a9b69653a9526532a261a621632153219570974021303210a6b9a9b6639592656174769395735273907396537053a9524031a621652163215321957032707350435021303210a6b96395437592659573927352739073507396537053a952a2816521632153215021957054707350213032106395926595739273527390739653925365216321502153707350213073203210532150212130957350736372927032707320
private theorem box27489_13_gram3_checked : box27489_13_gram3.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27489_13_gram3_run (by decide +kernel)

private def box27489_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram2_right.bind (run row27489Orientation.signs 10 0x9670762060949670762060949670957360727130))).map Grid.toRows)
private def box27489_13_gram4_run0 : Option (Grid 12) := box27489_13_gram4_run0Rows.map Grid.ofRows
private theorem box27489_13_gram4_run0_eq : (box27489_13_gram2_right.bind (run row27489Orientation.signs 10 0x9670762060949670762060949670957360727130)) = box27489_13_gram4_run0 := by decide +kernel

private theorem box27489_13_gram4_run : box27489_13_gram2_right.bind (run row27489Orientation.signs 10 0x9670762060949670762060949670957360727130) = box27489_13_gram4_run0 :=
  box27489_13_gram4_run0_eq

private def box27489_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram4_run0 0 0 1 7 (-128230546486575) false).map Grid.toRows)
private def box27489_13_gram4_left : Option (Grid 12) := box27489_13_gram4_leftRows.map Grid.ofRows
private theorem box27489_13_gram4_left_eq : splitChild? row27489Orientation.signs box27489_13_gram4_run0 0 0 1 7 (-128230546486575) false = box27489_13_gram4_left := by decide +kernel

private def box27489_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram4_run0 0 0 1 7 (-128230546486575) true).map Grid.toRows)
private def box27489_13_gram4_right : Option (Grid 12) := box27489_13_gram4_rightRows.map Grid.ofRows
private theorem box27489_13_gram4_right_eq : splitChild? row27489Orientation.signs box27489_13_gram4_run0 0 0 1 7 (-128230546486575) true = box27489_13_gram4_right := by decide +kernel

private def box27489_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram4_left.bind (run row27489Orientation.signs 32 0x964096baa6b9a9b6a9756094976495739073a681a7514051963140318621632191704350954071302130762073103210a17563946094617497649173217390735073867263726072a7815471437182713271a7517031762143707310))).map Grid.toRows)
private def box27489_13_gram5_run0 : Option (Grid 12) := box27489_13_gram5_run0Rows.map Grid.ofRows
private theorem box27489_13_gram5_run0_eq : (box27489_13_gram4_left.bind (run row27489Orientation.signs 32 0x964096baa6b9a9b6a9756094976495739073a681a7514051963140318621632191704350954071302130762073103210a17563946094617497649173217390735073867263726072a7815471437182713271a7517031762143707310)) = box27489_13_gram5_run0 := by decide +kernel

private def box27489_13_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram5_run0.bind (run row27489Orientation.signs 14 0x964096baa6b9a9b6a9756094976495739073a681a751405196314031))).map Grid.toRows)
private def box27489_13_gram5_run32 : Option (Grid 12) := box27489_13_gram5_run32Rows.map Grid.ofRows
private theorem box27489_13_gram5_run32_eq : (box27489_13_gram5_run0.bind (run row27489Orientation.signs 14 0x964096baa6b9a9b6a9756094976495739073a681a751405196314031)) = box27489_13_gram5_run32 := by decide +kernel

private theorem box27489_13_gram5_run : box27489_13_gram4_left.bind (run row27489Orientation.signs 46 0x964096baa6b9a9b6a9756094976495739073a681a7514051963140318621632191704350954071302130762073103210a17563946094617497649173217390735073867263726072a7815471437182713271a7517031762143707310) = box27489_13_gram5_run32 :=
  run_from_eq row27489Orientation.signs 32 14 0x964096baa6b9a9b6a9756094976495739073a681a7514051963140318621632191704350954071302130762073103210a17563946094617497649173217390735073867263726072a7815471437182713271a7517031762143707310 box27489_13_gram5_run0_eq (box27489_13_gram5_run32_eq)

def box27489_13_gram5 : Tree 12 := .close 46 0x964096baa6b9a9b6a9756094976495739073a681a7514051963140318621632191704350954071302130762073103210a17563946094617497649173217390735073867263726072a7815471437182713271a7517031762143707310
private theorem box27489_13_gram5_checked : box27489_13_gram5.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27489_13_gram5_run (by decide +kernel)

private def box27489_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram4_right.bind (run row27489Orientation.signs 10 0x6094925353414031435095409264425354714371))).map Grid.toRows)
private def box27489_13_gram6_run0 : Option (Grid 12) := box27489_13_gram6_run0Rows.map Grid.ofRows
private theorem box27489_13_gram6_run0_eq : (box27489_13_gram4_right.bind (run row27489Orientation.signs 10 0x6094925353414031435095409264425354714371)) = box27489_13_gram6_run0 := by decide +kernel

private theorem box27489_13_gram6_run : box27489_13_gram4_right.bind (run row27489Orientation.signs 10 0x6094925353414031435095409264425354714371) = box27489_13_gram6_run0 :=
  box27489_13_gram6_run0_eq

private def box27489_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram6_run0 0 0 0 7 (69732807750974) false).map Grid.toRows)
private def box27489_13_gram6_left : Option (Grid 12) := box27489_13_gram6_leftRows.map Grid.ofRows
private theorem box27489_13_gram6_left_eq : splitChild? row27489Orientation.signs box27489_13_gram6_run0 0 0 0 7 (69732807750974) false = box27489_13_gram6_left := by decide +kernel

private def box27489_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram6_run0 0 0 0 7 (69732807750974) true).map Grid.toRows)
private def box27489_13_gram6_right : Option (Grid 12) := box27489_13_gram6_rightRows.map Grid.ofRows
private theorem box27489_13_gram6_right_eq : splitChild? row27489Orientation.signs box27489_13_gram6_run0 0 0 0 7 (69732807750974) true = box27489_13_gram6_right := by decide +kernel

private def box27489_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram6_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762150219270213076203210529760946174976492649073967290724251927042704350954021307620321052976094976492649073403160215021967092704270435021307620321060949764907350734271425153414031602150219670435021309764957350739670327076207310))).map Grid.toRows)
private def box27489_13_gram7_run0 : Option (Grid 12) := box27489_13_gram7_run0Rows.map Grid.ofRows
private theorem box27489_13_gram7_run0_eq : (box27489_13_gram6_left.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762150219270213076203210529760946174976492649073967290724251927042704350954021307620321052976094976492649073403160215021967092704270435021307620321060949764907350734271425153414031602150219670435021309764957350739670327076207310)) = box27489_13_gram7_run0 := by decide +kernel

private def box27489_13_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram7_run0.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a2814251534140317621502192702130762032105297609461749764926490739672907242519270427043509540213076203210529760949764))).map Grid.toRows)
private def box27489_13_gram7_run32 : Option (Grid 12) := box27489_13_gram7_run32Rows.map Grid.ofRows
private theorem box27489_13_gram7_run32_eq : (box27489_13_gram7_run0.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a2814251534140317621502192702130762032105297609461749764926490739672907242519270427043509540213076203210529760949764)) = box27489_13_gram7_run32 := by decide +kernel

private def box27489_13_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram7_run32.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b95297609491746174976492649073507396728672))).map Grid.toRows)
private def box27489_13_gram7_run64 : Option (Grid 12) := box27489_13_gram7_run64Rows.map Grid.ofRows
private theorem box27489_13_gram7_run64_eq : (box27489_13_gram7_run32.bind (run row27489Orientation.signs 32 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b95297609491746174976492649073507396728672)) = box27489_13_gram7_run64 := by decide +kernel

private def box27489_13_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram7_run64.bind (run row27489Orientation.signs 15 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194))).map Grid.toRows)
private def box27489_13_gram7_run96 : Option (Grid 12) := box27489_13_gram7_run96Rows.map Grid.ofRows
private theorem box27489_13_gram7_run96_eq : (box27489_13_gram7_run64.bind (run row27489Orientation.signs 15 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194)) = box27489_13_gram7_run96 := by decide +kernel

private theorem box27489_13_gram7_run : box27489_13_gram6_left.bind (run row27489Orientation.signs 111 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762150219270213076203210529760946174976492649073967290724251927042704350954021307620321052976094976492649073403160215021967092704270435021307620321060949764907350734271425153414031602150219670435021309764957350739670327076207310) = box27489_13_gram7_run96 :=
  run_from_eq row27489Orientation.signs 32 79 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762150219270213076203210529760946174976492649073967290724251927042704350954021307620321052976094976492649073403160215021967092704270435021307620321060949764907350734271425153414031602150219670435021309764957350739670327076207310 box27489_13_gram7_run0_eq (run_from_eq row27489Orientation.signs 32 47 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a2814251534140317621502192702130762032105297609461749764926490739672907242519270427043509540213076203210529760949764 box27489_13_gram7_run32_eq (run_from_eq row27489Orientation.signs 32 15 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b95297609491746174976492649073507396728672 box27489_13_gram7_run64_eq (box27489_13_gram7_run96_eq)))

def box27489_13_gram7 : Tree 12 := .close 111 0x96baa6b9a9b69672a9529532a681a261954192709130a6b95297a9b66194976492649073967286729072a95291529532a681a2614251954153417621927042704350913076203210a6b952976094917461749764926490735073967286729072a9529532a281425153414031762150219270213076203210529760946174976492649073967290724251927042704350954021307620321052976094976492649073403160215021967092704270435021307620321060949764907350734271425153414031602150219670435021309764957350739670327076207310
private theorem box27489_13_gram7_checked : box27489_13_gram7.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27489_13_gram7_run (by decide +kernel)

private def box27489_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram6_right.bind (run row27489Orientation.signs 11 0x70966094976490736072403196704370764076207310))).map Grid.toRows)
private def box27489_13_gram8_run0 : Option (Grid 12) := box27489_13_gram8_run0Rows.map Grid.ofRows
private theorem box27489_13_gram8_run0_eq : (box27489_13_gram6_right.bind (run row27489Orientation.signs 11 0x70966094976490736072403196704370764076207310)) = box27489_13_gram8_run0 := by decide +kernel

private theorem box27489_13_gram8_run : box27489_13_gram6_right.bind (run row27489Orientation.signs 11 0x70966094976490736072403196704370764076207310) = box27489_13_gram8_run0 :=
  box27489_13_gram8_run0_eq

def box27489_13_gram8 : Tree 12 := .close 11 0x70966094976490736072403196704370764076207310
private theorem box27489_13_gram8_checked : box27489_13_gram8.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram8_run (by decide +kernel)

def box27489_13_gram6 : Tree 12 := .split 10 0x6094925353414031435095409264425354714371 0 7 (69732807750974) box27489_13_gram7 box27489_13_gram8
private theorem box27489_13_gram6_checked : box27489_13_gram6.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram4_right = true :=
  Tree.checkToFrom_split_eq box27489_13_gram6_run box27489_13_gram6_left_eq box27489_13_gram6_right_eq box27489_13_gram7_checked box27489_13_gram8_checked

def box27489_13_gram4 : Tree 12 := .split 10 0x9670762060949670762060949670957360727130 1 7 (-128230546486575) box27489_13_gram5 box27489_13_gram6
private theorem box27489_13_gram4_checked : box27489_13_gram4.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27489_13_gram4_run box27489_13_gram4_left_eq box27489_13_gram4_right_eq box27489_13_gram5_checked box27489_13_gram6_checked

def box27489_13_gram2 : Tree 12 := .split 5 0x95419173547173217130 0 7 (55715969201425) box27489_13_gram3 box27489_13_gram4
private theorem box27489_13_gram2_checked : box27489_13_gram2.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27489_13_gram2_run box27489_13_gram2_left_eq box27489_13_gram2_right_eq box27489_13_gram3_checked box27489_13_gram4_checked

private def box27489_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram1_right.bind (run row27489Orientation.signs 1 0x3071))).map Grid.toRows)
private def box27489_13_gram9_run0 : Option (Grid 12) := box27489_13_gram9_run0Rows.map Grid.ofRows
private theorem box27489_13_gram9_run0_eq : (box27489_13_gram1_right.bind (run row27489Orientation.signs 1 0x3071)) = box27489_13_gram9_run0 := by decide +kernel

private theorem box27489_13_gram9_run : box27489_13_gram1_right.bind (run row27489Orientation.signs 1 0x3071) = box27489_13_gram9_run0 :=
  box27489_13_gram9_run0_eq

def box27489_13_gram9 : Tree 12 := .close 1 0x3071
private theorem box27489_13_gram9_checked : box27489_13_gram9.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram9_run (by decide +kernel)

def box27489_13_gram1 : Tree 12 := .split 14 0x321021303210a1756174502171302130a287a7818271327170417621 0 7 (83749646300523) box27489_13_gram2 box27489_13_gram9
private theorem box27489_13_gram1_checked : box27489_13_gram1.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27489_13_gram1_run box27489_13_gram1_left_eq box27489_13_gram1_right_eq box27489_13_gram2_checked box27489_13_gram9_checked

private def box27489_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram0_right.bind (run row27489Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27489_13_gram10_run0 : Option (Grid 12) := box27489_13_gram10_run0Rows.map Grid.ofRows
private theorem box27489_13_gram10_run0_eq : (box27489_13_gram0_right.bind (run row27489Orientation.signs 1 0x9174)) = box27489_13_gram10_run0 := by decide +kernel

private theorem box27489_13_gram10_run : box27489_13_gram0_right.bind (run row27489Orientation.signs 1 0x9174) = box27489_13_gram10_run0 :=
  box27489_13_gram10_run0_eq

private def box27489_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram10_run0 0 0 0 7 (104244834329740) false).map Grid.toRows)
private def box27489_13_gram10_left : Option (Grid 12) := box27489_13_gram10_leftRows.map Grid.ofRows
private theorem box27489_13_gram10_left_eq : splitChild? row27489Orientation.signs box27489_13_gram10_run0 0 0 0 7 (104244834329740) false = box27489_13_gram10_left := by decide +kernel

private def box27489_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram10_run0 0 0 0 7 (104244834329740) true).map Grid.toRows)
private def box27489_13_gram10_right : Option (Grid 12) := box27489_13_gram10_rightRows.map Grid.ofRows
private theorem box27489_13_gram10_right_eq : splitChild? row27489Orientation.signs box27489_13_gram10_run0 0 0 0 7 (104244834329740) true = box27489_13_gram10_right := by decide +kernel

private def box27489_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram10_left.bind (run row27489Orientation.signs 1 0x7390))).map Grid.toRows)
private def box27489_13_gram11_run0 : Option (Grid 12) := box27489_13_gram11_run0Rows.map Grid.ofRows
private theorem box27489_13_gram11_run0_eq : (box27489_13_gram10_left.bind (run row27489Orientation.signs 1 0x7390)) = box27489_13_gram11_run0 := by decide +kernel

private theorem box27489_13_gram11_run : box27489_13_gram10_left.bind (run row27489Orientation.signs 1 0x7390) = box27489_13_gram11_run0 :=
  box27489_13_gram11_run0_eq

private def box27489_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram11_run0 0 0 1 7 (-72925788171038) false).map Grid.toRows)
private def box27489_13_gram11_left : Option (Grid 12) := box27489_13_gram11_leftRows.map Grid.ofRows
private theorem box27489_13_gram11_left_eq : splitChild? row27489Orientation.signs box27489_13_gram11_run0 0 0 1 7 (-72925788171038) false = box27489_13_gram11_left := by decide +kernel

private def box27489_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram11_run0 0 0 1 7 (-72925788171038) true).map Grid.toRows)
private def box27489_13_gram11_right : Option (Grid 12) := box27489_13_gram11_rightRows.map Grid.ofRows
private theorem box27489_13_gram11_right_eq : splitChild? row27489Orientation.signs box27489_13_gram11_run0 0 0 1 7 (-72925788171038) true = box27489_13_gram11_right := by decide +kernel

private theorem box27489_13_gram12_run : box27489_13_gram11_left.bind (run row27489Orientation.signs 0 0x0) = box27489_13_gram11_left :=
  run_from_zero row27489Orientation.signs 0 box27489_13_gram11_left

private def box27489_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram11_left 0 0 0 7 (65963563216034) false).map Grid.toRows)
private def box27489_13_gram12_left : Option (Grid 12) := box27489_13_gram12_leftRows.map Grid.ofRows
private theorem box27489_13_gram12_left_eq : splitChild? row27489Orientation.signs box27489_13_gram11_left 0 0 0 7 (65963563216034) false = box27489_13_gram12_left := by decide +kernel

private def box27489_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram11_left 0 0 0 7 (65963563216034) true).map Grid.toRows)
private def box27489_13_gram12_right : Option (Grid 12) := box27489_13_gram12_rightRows.map Grid.ofRows
private theorem box27489_13_gram12_right_eq : splitChild? row27489Orientation.signs box27489_13_gram11_left 0 0 0 7 (65963563216034) true = box27489_13_gram12_right := by decide +kernel

private def box27489_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram12_left.bind (run row27489Orientation.signs 15 0x732032104251602150212130321054712130632032102130609496713270))).map Grid.toRows)
private def box27489_13_gram13_run0 : Option (Grid 12) := box27489_13_gram13_run0Rows.map Grid.ofRows
private theorem box27489_13_gram13_run0_eq : (box27489_13_gram12_left.bind (run row27489Orientation.signs 15 0x732032104251602150212130321054712130632032102130609496713270)) = box27489_13_gram13_run0 := by decide +kernel

private theorem box27489_13_gram13_run : box27489_13_gram12_left.bind (run row27489Orientation.signs 15 0x732032104251602150212130321054712130632032102130609496713270) = box27489_13_gram13_run0 :=
  box27489_13_gram13_run0_eq

private def box27489_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram13_run0 0 0 0 7 (46822927659181) false).map Grid.toRows)
private def box27489_13_gram13_left : Option (Grid 12) := box27489_13_gram13_leftRows.map Grid.ofRows
private theorem box27489_13_gram13_left_eq : splitChild? row27489Orientation.signs box27489_13_gram13_run0 0 0 0 7 (46822927659181) false = box27489_13_gram13_left := by decide +kernel

private def box27489_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram13_run0 0 0 0 7 (46822927659181) true).map Grid.toRows)
private def box27489_13_gram13_right : Option (Grid 12) := box27489_13_gram13_rightRows.map Grid.ofRows
private theorem box27489_13_gram13_right_eq : splitChild? row27489Orientation.signs box27489_13_gram13_run0 0 0 0 7 (46822927659181) true = box27489_13_gram13_right := by decide +kernel

private def box27489_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram13_left.bind (run row27489Orientation.signs 2 0x73207310))).map Grid.toRows)
private def box27489_13_gram14_run0 : Option (Grid 12) := box27489_13_gram14_run0Rows.map Grid.ofRows
private theorem box27489_13_gram14_run0_eq : (box27489_13_gram13_left.bind (run row27489Orientation.signs 2 0x73207310)) = box27489_13_gram14_run0 := by decide +kernel

private theorem box27489_13_gram14_run : box27489_13_gram13_left.bind (run row27489Orientation.signs 2 0x73207310) = box27489_13_gram14_run0 :=
  box27489_13_gram14_run0_eq

def box27489_13_gram14 : Tree 12 := .close 2 0x73207310
private theorem box27489_13_gram14_checked : box27489_13_gram14.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box27489_13_gram14_run (by decide +kernel)

private def box27489_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram13_right.bind (run row27489Orientation.signs 32 0x3120329773966395926565749764769365939653953295417621652163215470917021307320612053105210321063956094657461749764926496539532547152714271507140519541923176216521632150219570547091707130213073205310321063946174926496534271507176216521632150214370427095402130507354714071954153216370327071307310))).map Grid.toRows)
private def box27489_13_gram15_run0 : Option (Grid 12) := box27489_13_gram15_run0Rows.map Grid.ofRows
private theorem box27489_13_gram15_run0_eq : (box27489_13_gram13_right.bind (run row27489Orientation.signs 32 0x3120329773966395926565749764769365939653953295417621652163215470917021307320612053105210321063956094657461749764926496539532547152714271507140519541923176216521632150219570547091707130213073205310321063946174926496534271507176216521632150214370427095402130507354714071954153216370327071307310)) = box27489_13_gram15_run0 := by decide +kernel

private def box27489_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram15_run0.bind (run row27489Orientation.signs 32 0x31203297739663959265657497647693659396539532954176216521632154709170213073206120531052103210639560946574617497649264965395325471527142715071405195419231762165216321))).map Grid.toRows)
private def box27489_13_gram15_run32 : Option (Grid 12) := box27489_13_gram15_run32Rows.map Grid.ofRows
private theorem box27489_13_gram15_run32_eq : (box27489_13_gram15_run0.bind (run row27489Orientation.signs 32 0x31203297739663959265657497647693659396539532954176216521632154709170213073206120531052103210639560946574617497649264965395325471527142715071405195419231762165216321)) = box27489_13_gram15_run32 := by decide +kernel

private def box27489_13_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram15_run32.bind (run row27489Orientation.signs 9 0x312032977396639592656574976476936593))).map Grid.toRows)
private def box27489_13_gram15_run64 : Option (Grid 12) := box27489_13_gram15_run64Rows.map Grid.ofRows
private theorem box27489_13_gram15_run64_eq : (box27489_13_gram15_run32.bind (run row27489Orientation.signs 9 0x312032977396639592656574976476936593)) = box27489_13_gram15_run64 := by decide +kernel

private theorem box27489_13_gram15_run : box27489_13_gram13_right.bind (run row27489Orientation.signs 73 0x3120329773966395926565749764769365939653953295417621652163215470917021307320612053105210321063956094657461749764926496539532547152714271507140519541923176216521632150219570547091707130213073205310321063946174926496534271507176216521632150214370427095402130507354714071954153216370327071307310) = box27489_13_gram15_run64 :=
  run_from_eq row27489Orientation.signs 32 41 0x3120329773966395926565749764769365939653953295417621652163215470917021307320612053105210321063956094657461749764926496539532547152714271507140519541923176216521632150219570547091707130213073205310321063946174926496534271507176216521632150214370427095402130507354714071954153216370327071307310 box27489_13_gram15_run0_eq (run_from_eq row27489Orientation.signs 32 9 0x31203297739663959265657497647693659396539532954176216521632154709170213073206120531052103210639560946574617497649264965395325471527142715071405195419231762165216321 box27489_13_gram15_run32_eq (box27489_13_gram15_run64_eq))

def box27489_13_gram15 : Tree 12 := .close 73 0x3120329773966395926565749764769365939653953295417621652163215470917021307320612053105210321063956094657461749764926496539532547152714271507140519541923176216521632150219570547091707130213073205310321063946174926496534271507176216521632150214370427095402130507354714071954153216370327071307310
private theorem box27489_13_gram15_checked : box27489_13_gram15.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram15_run (by decide +kernel)

def box27489_13_gram13 : Tree 12 := .split 15 0x732032104251602150212130321054712130632032102130609496713270 0 7 (46822927659181) box27489_13_gram14 box27489_13_gram15
private theorem box27489_13_gram13_checked : box27489_13_gram13.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27489_13_gram13_run box27489_13_gram13_left_eq box27489_13_gram13_right_eq box27489_13_gram14_checked box27489_13_gram15_checked

private theorem box27489_13_gram16_run : box27489_13_gram12_right.bind (run row27489Orientation.signs 0 0x0) = box27489_13_gram12_right :=
  run_from_zero row27489Orientation.signs 0 box27489_13_gram12_right

private def box27489_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram12_right 0 0 1 7 (-93546801185523) false).map Grid.toRows)
private def box27489_13_gram16_left : Option (Grid 12) := box27489_13_gram16_leftRows.map Grid.ofRows
private theorem box27489_13_gram16_left_eq : splitChild? row27489Orientation.signs box27489_13_gram12_right 0 0 1 7 (-93546801185523) false = box27489_13_gram16_left := by decide +kernel

private def box27489_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram12_right 0 0 1 7 (-93546801185523) true).map Grid.toRows)
private def box27489_13_gram16_right : Option (Grid 12) := box27489_13_gram16_rightRows.map Grid.ofRows
private theorem box27489_13_gram16_right_eq : splitChild? row27489Orientation.signs box27489_13_gram12_right 0 0 1 7 (-93546801185523) true = box27489_13_gram16_right := by decide +kernel

private def box27489_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram16_left.bind (run row27489Orientation.signs 6 0x609495419670607254717621))).map Grid.toRows)
private def box27489_13_gram17_run0 : Option (Grid 12) := box27489_13_gram17_run0Rows.map Grid.ofRows
private theorem box27489_13_gram17_run0_eq : (box27489_13_gram16_left.bind (run row27489Orientation.signs 6 0x609495419670607254717621)) = box27489_13_gram17_run0 := by decide +kernel

private theorem box27489_13_gram17_run : box27489_13_gram16_left.bind (run row27489Orientation.signs 6 0x609495419670607254717621) = box27489_13_gram17_run0 :=
  box27489_13_gram17_run0_eq

private def box27489_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram17_run0 0 0 0 7 (85104198772887) false).map Grid.toRows)
private def box27489_13_gram17_left : Option (Grid 12) := box27489_13_gram17_leftRows.map Grid.ofRows
private theorem box27489_13_gram17_left_eq : splitChild? row27489Orientation.signs box27489_13_gram17_run0 0 0 0 7 (85104198772887) false = box27489_13_gram17_left := by decide +kernel

private def box27489_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram17_run0 0 0 0 7 (85104198772887) true).map Grid.toRows)
private def box27489_13_gram17_right : Option (Grid 12) := box27489_13_gram17_rightRows.map Grid.ofRows
private theorem box27489_13_gram17_right_eq : splitChild? row27489Orientation.signs box27489_13_gram17_run0 0 0 0 7 (85104198772887) true = box27489_13_gram17_right := by decide +kernel

private def box27489_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram17_left.bind (run row27489Orientation.signs 31 0x4297976450219670927021307620321091749764925360729670764095409230213076203210609460725021967076402130762060949670327076207310))).map Grid.toRows)
private def box27489_13_gram18_run0 : Option (Grid 12) := box27489_13_gram18_run0Rows.map Grid.ofRows
private theorem box27489_13_gram18_run0_eq : (box27489_13_gram17_left.bind (run row27489Orientation.signs 31 0x4297976450219670927021307620321091749764925360729670764095409230213076203210609460725021967076402130762060949670327076207310)) = box27489_13_gram18_run0 := by decide +kernel

private theorem box27489_13_gram18_run : box27489_13_gram17_left.bind (run row27489Orientation.signs 31 0x4297976450219670927021307620321091749764925360729670764095409230213076203210609460725021967076402130762060949670327076207310) = box27489_13_gram18_run0 :=
  box27489_13_gram18_run0_eq

private def box27489_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram18_run0 0 0 1 7 (-103857307692766) false).map Grid.toRows)
private def box27489_13_gram18_left : Option (Grid 12) := box27489_13_gram18_leftRows.map Grid.ofRows
private theorem box27489_13_gram18_left_eq : splitChild? row27489Orientation.signs box27489_13_gram18_run0 0 0 1 7 (-103857307692766) false = box27489_13_gram18_left := by decide +kernel

private def box27489_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram18_run0 0 0 1 7 (-103857307692766) true).map Grid.toRows)
private def box27489_13_gram18_right : Option (Grid 12) := box27489_13_gram18_rightRows.map Grid.ofRows
private theorem box27489_13_gram18_right_eq : splitChild? row27489Orientation.signs box27489_13_gram18_run0 0 0 1 7 (-103857307692766) true = box27489_13_gram18_right := by decide +kernel

private def box27489_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram18_left.bind (run row27489Orientation.signs 32 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764926491649053967290724251954153412130321052973295617497649164967263709270435076409540213076203210529750973295609491746174976492649672907260724251954153415021927043507640954021307620321052975097329560949174976492649672907260724251954153414350764095407620529750976094917497649264967290724251954192707620529791749764926460724251967042707640954076206094507340719541534140314350547143717310))).map Grid.toRows)
private def box27489_13_gram19_run0 : Option (Grid 12) := box27489_13_gram19_run0Rows.map Grid.ofRows
private theorem box27489_13_gram19_run0_eq : (box27489_13_gram18_left.bind (run row27489Orientation.signs 32 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764926491649053967290724251954153412130321052973295617497649164967263709270435076409540213076203210529750973295609491746174976492649672907260724251954153415021927043507640954021307620321052975097329560949174976492649672907260724251954153414350764095407620529750976094917497649264967290724251954192707620529791749764926460724251967042707640954076206094507340719541534140314350547143717310)) = box27489_13_gram19_run0 := by decide +kernel

private def box27489_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram19_run0.bind (run row27489Orientation.signs 32 0x709690536072953253215021764021307620321052973295609497649264965390539072607242714251405195415341652163215021637043507640954021307620321052975097639532956094657497649264916490539672907242519541534121303210529732956174976491649672637092704350764095402130762032105297509732956094917461749764926496729072607242519541534150219270435076409540213076203210529750973295609491749764926496729072607242519541534143507640954076205297))).map Grid.toRows)
private def box27489_13_gram19_run32 : Option (Grid 12) := box27489_13_gram19_run32Rows.map Grid.ofRows
private theorem box27489_13_gram19_run32_eq : (box27489_13_gram19_run0.bind (run row27489Orientation.signs 32 0x709690536072953253215021764021307620321052973295609497649264965390539072607242714251405195415341652163215021637043507640954021307620321052975097639532956094657497649264916490539672907242519541534121303210529732956174976491649672637092704350764095402130762032105297509732956094917461749764926496729072607242519541534150219270435076409540213076203210529750973295609491749764926496729072607242519541534143507640954076205297)) = box27489_13_gram19_run32 := by decide +kernel

private def box27489_13_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram19_run32.bind (run row27489Orientation.signs 32 0x7096905360729532532150217640213076203210529732956094976492649653905390726072427142514051954153416521632150216370435076409540213076203210529750976395329560946574976492649164905396729072425195415341213032105297329561749764916496726370927043507640954021307620321052975097329560949174617497649264))).map Grid.toRows)
private def box27489_13_gram19_run64 : Option (Grid 12) := box27489_13_gram19_run64Rows.map Grid.ofRows
private theorem box27489_13_gram19_run64_eq : (box27489_13_gram19_run32.bind (run row27489Orientation.signs 32 0x7096905360729532532150217640213076203210529732956094976492649653905390726072427142514051954153416521632150216370435076409540213076203210529750976395329560946574976492649164905396729072425195415341213032105297329561749764916496726370927043507640954021307620321052975097329560949174617497649264)) = box27489_13_gram19_run64 := by decide +kernel

private def box27489_13_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram19_run64.bind (run row27489Orientation.signs 32 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764))).map Grid.toRows)
private def box27489_13_gram19_run96 : Option (Grid 12) := box27489_13_gram19_run96Rows.map Grid.ofRows
private theorem box27489_13_gram19_run96_eq : (box27489_13_gram19_run64.bind (run row27489Orientation.signs 32 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764)) = box27489_13_gram19_run96 := by decide +kernel

private def box27489_13_gram19_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram19_run96.bind (run row27489Orientation.signs 9 0x709690536072953253215021764021307620))).map Grid.toRows)
private def box27489_13_gram19_run128 : Option (Grid 12) := box27489_13_gram19_run128Rows.map Grid.ofRows
private theorem box27489_13_gram19_run128_eq : (box27489_13_gram19_run96.bind (run row27489Orientation.signs 9 0x709690536072953253215021764021307620)) = box27489_13_gram19_run128 := by decide +kernel

private theorem box27489_13_gram19_run : box27489_13_gram18_left.bind (run row27489Orientation.signs 137 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764926491649053967290724251954153412130321052973295617497649164967263709270435076409540213076203210529750973295609491746174976492649672907260724251954153415021927043507640954021307620321052975097329560949174976492649672907260724251954153414350764095407620529750976094917497649264967290724251954192707620529791749764926460724251967042707640954076206094507340719541534140314350547143717310) = box27489_13_gram19_run128 :=
  run_from_eq row27489Orientation.signs 32 105 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764926491649053967290724251954153412130321052973295617497649164967263709270435076409540213076203210529750973295609491746174976492649672907260724251954153415021927043507640954021307620321052975097329560949174976492649672907260724251954153414350764095407620529750976094917497649264967290724251954192707620529791749764926460724251967042707640954076206094507340719541534140314350547143717310 box27489_13_gram19_run0_eq (run_from_eq row27489Orientation.signs 32 73 0x709690536072953253215021764021307620321052973295609497649264965390539072607242714251405195415341652163215021637043507640954021307620321052975097639532956094657497649264916490539672907242519541534121303210529732956174976491649672637092704350764095402130762032105297509732956094917461749764926496729072607242519541534150219270435076409540213076203210529750973295609491749764926496729072607242519541534143507640954076205297 box27489_13_gram19_run32_eq (run_from_eq row27489Orientation.signs 32 41 0x7096905360729532532150217640213076203210529732956094976492649653905390726072427142514051954153416521632150216370435076409540213076203210529750976395329560946574976492649164905396729072425195415341213032105297329561749764916496726370927043507640954021307620321052975097329560949174617497649264 box27489_13_gram19_run64_eq (run_from_eq row27489Orientation.signs 32 9 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764 box27489_13_gram19_run96_eq (box27489_13_gram19_run128_eq))))

def box27489_13_gram19 : Tree 12 := .close 137 0x70969053607295325321502176402130762032105297329560949764926496539053907260724271425140519541534165216321502163704350764095402130762032105297509763953295609465749764926491649053967290724251954153412130321052973295617497649164967263709270435076409540213076203210529750973295609491746174976492649672907260724251954153415021927043507640954021307620321052975097329560949174976492649672907260724251954153414350764095407620529750976094917497649264967290724251954192707620529791749764926460724251967042707640954076206094507340719541534140314350547143717310
private theorem box27489_13_gram19_checked : box27489_13_gram19.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box27489_13_gram19_run (by decide +kernel)

private def box27489_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram18_right.bind (run row27489Orientation.signs 7 0x7096607270627640762060944071))).map Grid.toRows)
private def box27489_13_gram20_run0 : Option (Grid 12) := box27489_13_gram20_run0Rows.map Grid.ofRows
private theorem box27489_13_gram20_run0_eq : (box27489_13_gram18_right.bind (run row27489Orientation.signs 7 0x7096607270627640762060944071)) = box27489_13_gram20_run0 := by decide +kernel

private theorem box27489_13_gram20_run : box27489_13_gram18_right.bind (run row27489Orientation.signs 7 0x7096607270627640762060944071) = box27489_13_gram20_run0 :=
  box27489_13_gram20_run0_eq

def box27489_13_gram20 : Tree 12 := .close 7 0x7096607270627640762060944071
private theorem box27489_13_gram20_checked : box27489_13_gram20.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram20_run (by decide +kernel)

def box27489_13_gram18 : Tree 12 := .split 31 0x4297976450219670927021307620321091749764925360729670764095409230213076203210609460725021967076402130762060949670327076207310 1 7 (-103857307692766) box27489_13_gram19 box27489_13_gram20
private theorem box27489_13_gram18_checked : box27489_13_gram18.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27489_13_gram18_run box27489_13_gram18_left_eq box27489_13_gram18_right_eq box27489_13_gram19_checked box27489_13_gram20_checked

private def box27489_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram17_right.bind (run row27489Orientation.signs 9 0x769096709760762060946072967076407620))).map Grid.toRows)
private def box27489_13_gram21_run0 : Option (Grid 12) := box27489_13_gram21_run0Rows.map Grid.ofRows
private theorem box27489_13_gram21_run0_eq : (box27489_13_gram17_right.bind (run row27489Orientation.signs 9 0x769096709760762060946072967076407620)) = box27489_13_gram21_run0 := by decide +kernel

private theorem box27489_13_gram21_run : box27489_13_gram17_right.bind (run row27489Orientation.signs 9 0x769096709760762060946072967076407620) = box27489_13_gram21_run0 :=
  box27489_13_gram21_run0_eq

def box27489_13_gram21 : Tree 12 := .close 9 0x769096709760762060946072967076407620
private theorem box27489_13_gram21_checked : box27489_13_gram21.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram21_run (by decide +kernel)

def box27489_13_gram17 : Tree 12 := .split 6 0x609495419670607254717621 0 7 (85104198772887) box27489_13_gram18 box27489_13_gram21
private theorem box27489_13_gram17_checked : box27489_13_gram17.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27489_13_gram17_run box27489_13_gram17_left_eq box27489_13_gram17_right_eq box27489_13_gram18_checked box27489_13_gram21_checked

private def box27489_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram16_right.bind (run row27489Orientation.signs 11 0x60727641617476206094967076206094607296717641))).map Grid.toRows)
private def box27489_13_gram22_run0 : Option (Grid 12) := box27489_13_gram22_run0Rows.map Grid.ofRows
private theorem box27489_13_gram22_run0_eq : (box27489_13_gram16_right.bind (run row27489Orientation.signs 11 0x60727641617476206094967076206094607296717641)) = box27489_13_gram22_run0 := by decide +kernel

private theorem box27489_13_gram22_run : box27489_13_gram16_right.bind (run row27489Orientation.signs 11 0x60727641617476206094967076206094607296717641) = box27489_13_gram22_run0 :=
  box27489_13_gram22_run0_eq

private def box27489_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram22_run0 0 0 0 7 (85104198772887) false).map Grid.toRows)
private def box27489_13_gram22_left : Option (Grid 12) := box27489_13_gram22_leftRows.map Grid.ofRows
private theorem box27489_13_gram22_left_eq : splitChild? row27489Orientation.signs box27489_13_gram22_run0 0 0 0 7 (85104198772887) false = box27489_13_gram22_left := by decide +kernel

private def box27489_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram22_run0 0 0 0 7 (85104198772887) true).map Grid.toRows)
private def box27489_13_gram22_right : Option (Grid 12) := box27489_13_gram22_rightRows.map Grid.ofRows
private theorem box27489_13_gram22_right_eq : splitChild? row27489Orientation.signs box27489_13_gram22_run0 0 0 0 7 (85104198772887) true = box27489_13_gram22_right := by decide +kernel

private def box27489_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram22_left.bind (run row27489Orientation.signs 32 0x9762923176909670927021709760713076207320731032107096907660949164607276909670213076203210907660946174976490646072967076402130762032106094976440719670327021607310))).map Grid.toRows)
private def box27489_13_gram23_run0 : Option (Grid 12) := box27489_13_gram23_run0Rows.map Grid.ofRows
private theorem box27489_13_gram23_run0_eq : (box27489_13_gram22_left.bind (run row27489Orientation.signs 32 0x9762923176909670927021709760713076207320731032107096907660949164607276909670213076203210907660946174976490646072967076402130762032106094976440719670327021607310)) = box27489_13_gram23_run0 := by decide +kernel

private def box27489_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram23_run0.bind (run row27489Orientation.signs 8 0x97629231769096709270217097607130))).map Grid.toRows)
private def box27489_13_gram23_run32 : Option (Grid 12) := box27489_13_gram23_run32Rows.map Grid.ofRows
private theorem box27489_13_gram23_run32_eq : (box27489_13_gram23_run0.bind (run row27489Orientation.signs 8 0x97629231769096709270217097607130)) = box27489_13_gram23_run32 := by decide +kernel

private theorem box27489_13_gram23_run : box27489_13_gram22_left.bind (run row27489Orientation.signs 40 0x9762923176909670927021709760713076207320731032107096907660949164607276909670213076203210907660946174976490646072967076402130762032106094976440719670327021607310) = box27489_13_gram23_run32 :=
  run_from_eq row27489Orientation.signs 32 8 0x9762923176909670927021709760713076207320731032107096907660949164607276909670213076203210907660946174976490646072967076402130762032106094976440719670327021607310 box27489_13_gram23_run0_eq (box27489_13_gram23_run32_eq)

def box27489_13_gram23 : Tree 12 := .close 40 0x9762923176909670927021709760713076207320731032107096907660949164607276909670213076203210907660946174976490646072967076402130762032106094976440719670327021607310
private theorem box27489_13_gram23_checked : box27489_13_gram23.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box27489_13_gram23_run (by decide +kernel)

private def box27489_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram22_right.bind (run row27489Orientation.signs 6 0x709660727062967076407620))).map Grid.toRows)
private def box27489_13_gram24_run0 : Option (Grid 12) := box27489_13_gram24_run0Rows.map Grid.ofRows
private theorem box27489_13_gram24_run0_eq : (box27489_13_gram22_right.bind (run row27489Orientation.signs 6 0x709660727062967076407620)) = box27489_13_gram24_run0 := by decide +kernel

private theorem box27489_13_gram24_run : box27489_13_gram22_right.bind (run row27489Orientation.signs 6 0x709660727062967076407620) = box27489_13_gram24_run0 :=
  box27489_13_gram24_run0_eq

def box27489_13_gram24 : Tree 12 := .close 6 0x709660727062967076407620
private theorem box27489_13_gram24_checked : box27489_13_gram24.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram24_run (by decide +kernel)

def box27489_13_gram22 : Tree 12 := .split 11 0x60727641617476206094967076206094607296717641 0 7 (85104198772887) box27489_13_gram23 box27489_13_gram24
private theorem box27489_13_gram22_checked : box27489_13_gram22.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box27489_13_gram22_run box27489_13_gram22_left_eq box27489_13_gram22_right_eq box27489_13_gram23_checked box27489_13_gram24_checked

def box27489_13_gram16 : Tree 12 := .split 0 0x0 1 7 (-93546801185523) box27489_13_gram17 box27489_13_gram22
private theorem box27489_13_gram16_checked : box27489_13_gram16.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27489_13_gram16_run box27489_13_gram16_left_eq box27489_13_gram16_right_eq box27489_13_gram17_checked box27489_13_gram22_checked

def box27489_13_gram12 : Tree 12 := .split 0 0x0 0 7 (65963563216034) box27489_13_gram13 box27489_13_gram16
private theorem box27489_13_gram12_checked : box27489_13_gram12.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram11_left = true :=
  Tree.checkToFrom_split_eq box27489_13_gram12_run box27489_13_gram12_left_eq box27489_13_gram12_right_eq box27489_13_gram13_checked box27489_13_gram16_checked

private def box27489_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram11_right.bind (run row27489Orientation.signs 32 0x7621213032103265657476417621213063953265957465747154965363525471536176416395639495746574715463529671547143719541657491747154637254717641))).map Grid.toRows)
private def box27489_13_gram25_run0 : Option (Grid 12) := box27489_13_gram25_run0Rows.map Grid.ofRows
private theorem box27489_13_gram25_run0_eq : (box27489_13_gram11_right.bind (run row27489Orientation.signs 32 0x7621213032103265657476417621213063953265957465747154965363525471536176416395639495746574715463529671547143719541657491747154637254717641)) = box27489_13_gram25_run0 := by decide +kernel

private def box27489_13_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram25_run0.bind (run row27489Orientation.signs 2 0x76212130))).map Grid.toRows)
private def box27489_13_gram25_run32 : Option (Grid 12) := box27489_13_gram25_run32Rows.map Grid.ofRows
private theorem box27489_13_gram25_run32_eq : (box27489_13_gram25_run0.bind (run row27489Orientation.signs 2 0x76212130)) = box27489_13_gram25_run32 := by decide +kernel

private theorem box27489_13_gram25_run : box27489_13_gram11_right.bind (run row27489Orientation.signs 34 0x7621213032103265657476417621213063953265957465747154965363525471536176416395639495746574715463529671547143719541657491747154637254717641) = box27489_13_gram25_run32 :=
  run_from_eq row27489Orientation.signs 32 2 0x7621213032103265657476417621213063953265957465747154965363525471536176416395639495746574715463529671547143719541657491747154637254717641 box27489_13_gram25_run0_eq (box27489_13_gram25_run32_eq)

def box27489_13_gram25 : Tree 12 := .close 34 0x7621213032103265657476417621213063953265957465747154965363525471536176416395639495746574715463529671547143719541657491747154637254717641
private theorem box27489_13_gram25_checked : box27489_13_gram25.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram25_run (by decide +kernel)

def box27489_13_gram11 : Tree 12 := .split 1 0x7390 1 7 (-72925788171038) box27489_13_gram12 box27489_13_gram25
private theorem box27489_13_gram11_checked : box27489_13_gram11.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27489_13_gram11_run box27489_13_gram11_left_eq box27489_13_gram11_right_eq box27489_13_gram12_checked box27489_13_gram25_checked

private def box27489_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram10_right.bind (run row27489Orientation.signs 7 0x4361631060727640609496717640))).map Grid.toRows)
private def box27489_13_gram26_run0 : Option (Grid 12) := box27489_13_gram26_run0Rows.map Grid.ofRows
private theorem box27489_13_gram26_run0_eq : (box27489_13_gram10_right.bind (run row27489Orientation.signs 7 0x4361631060727640609496717640)) = box27489_13_gram26_run0 := by decide +kernel

private theorem box27489_13_gram26_run : box27489_13_gram10_right.bind (run row27489Orientation.signs 7 0x4361631060727640609496717640) = box27489_13_gram26_run0 :=
  box27489_13_gram26_run0_eq

private def box27489_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram26_run0 0 0 1 7 (-72925788171038) false).map Grid.toRows)
private def box27489_13_gram26_left : Option (Grid 12) := box27489_13_gram26_leftRows.map Grid.ofRows
private theorem box27489_13_gram26_left_eq : splitChild? row27489Orientation.signs box27489_13_gram26_run0 0 0 1 7 (-72925788171038) false = box27489_13_gram26_left := by decide +kernel

private def box27489_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27489Orientation.signs box27489_13_gram26_run0 0 0 1 7 (-72925788171038) true).map Grid.toRows)
private def box27489_13_gram26_right : Option (Grid 12) := box27489_13_gram26_rightRows.map Grid.ofRows
private theorem box27489_13_gram26_right_eq : splitChild? row27489Orientation.signs box27489_13_gram26_run0 0 0 1 7 (-72925788171038) true = box27489_13_gram26_right := by decide +kernel

private def box27489_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram26_left.bind (run row27489Orientation.signs 10 0x9064607296317690967076407620639460949671))).map Grid.toRows)
private def box27489_13_gram27_run0 : Option (Grid 12) := box27489_13_gram27_run0Rows.map Grid.ofRows
private theorem box27489_13_gram27_run0_eq : (box27489_13_gram26_left.bind (run row27489Orientation.signs 10 0x9064607296317690967076407620639460949671)) = box27489_13_gram27_run0 := by decide +kernel

private theorem box27489_13_gram27_run : box27489_13_gram26_left.bind (run row27489Orientation.signs 10 0x9064607296317690967076407620639460949671) = box27489_13_gram27_run0 :=
  box27489_13_gram27_run0_eq

def box27489_13_gram27 : Tree 12 := .close 10 0x9064607296317690967076407620639460949671
private theorem box27489_13_gram27_checked : box27489_13_gram27.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27489_13_gram27_run (by decide +kernel)

private def box27489_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27489_13_gram26_right.bind (run row27489Orientation.signs 4 0x9064607296717641))).map Grid.toRows)
private def box27489_13_gram28_run0 : Option (Grid 12) := box27489_13_gram28_run0Rows.map Grid.ofRows
private theorem box27489_13_gram28_run0_eq : (box27489_13_gram26_right.bind (run row27489Orientation.signs 4 0x9064607296717641)) = box27489_13_gram28_run0 := by decide +kernel

private theorem box27489_13_gram28_run : box27489_13_gram26_right.bind (run row27489Orientation.signs 4 0x9064607296717641) = box27489_13_gram28_run0 :=
  box27489_13_gram28_run0_eq

def box27489_13_gram28 : Tree 12 := .close 4 0x9064607296717641
private theorem box27489_13_gram28_checked : box27489_13_gram28.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27489_13_gram28_run (by decide +kernel)

def box27489_13_gram26 : Tree 12 := .split 7 0x4361631060727640609496717640 1 7 (-72925788171038) box27489_13_gram27 box27489_13_gram28
private theorem box27489_13_gram26_checked : box27489_13_gram26.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27489_13_gram26_run box27489_13_gram26_left_eq box27489_13_gram26_right_eq box27489_13_gram27_checked box27489_13_gram28_checked

def box27489_13_gram10 : Tree 12 := .split 1 0x9174 0 7 (104244834329740) box27489_13_gram11 box27489_13_gram26
private theorem box27489_13_gram10_checked : box27489_13_gram10.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27489_13_gram10_run box27489_13_gram10_left_eq box27489_13_gram10_right_eq box27489_13_gram11_checked box27489_13_gram26_checked

def box27489_13_gram0 : Tree 12 := .split 5 0x32107094438143902150 1 7 (-114167814200008) box27489_13_gram1 box27489_13_gram10
private theorem box27489_13_gram0_checked : box27489_13_gram0.checkToFrom row27489Orientation.signs (fun _ => false) box27489_13_start = true :=
  Tree.checkToFrom_split_eq box27489_13_gram0_run box27489_13_gram0_left_eq box27489_13_gram0_right_eq box27489_13_gram1_checked box27489_13_gram10_checked

def box27489_13 : CoherenceTree 12 := .box box27489_13_gram0

theorem box27489_13_checked : box27489_13.withAngles row27489Pattern row27489Orientation.signs row27489Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27489Pattern) (s := row27489Orientation.signs) (cuts := row27489Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27489_13_gram0)
    box27489_13_start_eq box27489_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
