module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box09.Bounds

/-! # Gram checks for row 18909 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram1_left.bind (run row18909Orientation.signs 4 0xa397639791539531))).map Grid.toRows)
private def box18909_9_gram2_run0 : Option (Grid 12) := box18909_9_gram2_run0Rows.map Grid.ofRows
private theorem box18909_9_gram2_run0_eq : (box18909_9_gram1_left.bind (run row18909Orientation.signs 4 0xa397639791539531)) = box18909_9_gram2_run0 := by decide +kernel

private theorem box18909_9_gram2_run : box18909_9_gram1_left.bind (run row18909Orientation.signs 4 0xa397639791539531) = box18909_9_gram2_run0 :=
  box18909_9_gram2_run0_eq

private def box18909_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram2_run0 0 0 1 9 (68204958223993) false).map Grid.toRows)
private def box18909_9_gram2_left : Option (Grid 12) := box18909_9_gram2_leftRows.map Grid.ofRows
private theorem box18909_9_gram2_left_eq : splitChild? row18909Orientation.signs box18909_9_gram2_run0 0 0 1 9 (68204958223993) false = box18909_9_gram2_left := by decide +kernel

private def box18909_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram2_run0 0 0 1 9 (68204958223993) true).map Grid.toRows)
private def box18909_9_gram2_right : Option (Grid 12) := box18909_9_gram2_rightRows.map Grid.ofRows
private theorem box18909_9_gram2_right_eq : splitChild? row18909Orientation.signs box18909_9_gram2_run0 0 0 1 9 (68204958223993) true = box18909_9_gram2_right := by decide +kernel

private theorem box18909_9_gram3_run : box18909_9_gram2_left.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram2_left :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram2_left

private def box18909_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram2_left 0 0 5 9 (19257673100776) false).map Grid.toRows)
private def box18909_9_gram3_left : Option (Grid 12) := box18909_9_gram3_leftRows.map Grid.ofRows
private theorem box18909_9_gram3_left_eq : splitChild? row18909Orientation.signs box18909_9_gram2_left 0 0 5 9 (19257673100776) false = box18909_9_gram3_left := by decide +kernel

private def box18909_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram2_left 0 0 5 9 (19257673100776) true).map Grid.toRows)
private def box18909_9_gram3_right : Option (Grid 12) := box18909_9_gram3_rightRows.map Grid.ofRows
private theorem box18909_9_gram3_right_eq : splitChild? row18909Orientation.signs box18909_9_gram2_left 0 0 5 9 (19257673100776) true = box18909_9_gram3_right := by decide +kernel

private def box18909_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram3_left.bind (run row18909Orientation.signs 32 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b265765364539253653221303210639585946194759381939853215361526532759154916390213032109051543182319031213032109153215360525391439193518541503121303210819391532153549153919351))).map Grid.toRows)
private def box18909_9_gram4_run0 : Option (Grid 12) := box18909_9_gram4_run0Rows.map Grid.ofRows
private theorem box18909_9_gram4_run0_eq : (box18909_9_gram3_left.bind (run row18909Orientation.signs 32 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b265765364539253653221303210639585946194759381939853215361526532759154916390213032109051543182319031213032109153215360525391439193518541503121303210819391532153549153919351)) = box18909_9_gram4_run0 := by decide +kernel

private def box18909_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram4_run0.bind (run row18909Orientation.signs 32 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b2657653645392536532213032106395859461947593))).map Grid.toRows)
private def box18909_9_gram4_run32 : Option (Grid 12) := box18909_9_gram4_run32Rows.map Grid.ofRows
private theorem box18909_9_gram4_run32_eq : (box18909_9_gram4_run0.bind (run row18909Orientation.signs 32 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b2657653645392536532213032106395859461947593)) = box18909_9_gram4_run32 := by decide +kernel

private def box18909_9_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram4_run32.bind (run row18909Orientation.signs 32 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143))).map Grid.toRows)
private def box18909_9_gram4_run64 : Option (Grid 12) := box18909_9_gram4_run64Rows.map Grid.ofRows
private theorem box18909_9_gram4_run64_eq : (box18909_9_gram4_run32.bind (run row18909Orientation.signs 32 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143)) = box18909_9_gram4_run64 := by decide +kernel

private def box18909_9_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram4_run64.bind (run row18909Orientation.signs 25 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042))).map Grid.toRows)
private def box18909_9_gram4_run96 : Option (Grid 12) := box18909_9_gram4_run96Rows.map Grid.ofRows
private theorem box18909_9_gram4_run96_eq : (box18909_9_gram4_run64.bind (run row18909Orientation.signs 25 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042)) = box18909_9_gram4_run96 := by decide +kernel

private theorem box18909_9_gram4_run : box18909_9_gram3_left.bind (run row18909Orientation.signs 121 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b265765364539253653221303210639585946194759381939853215361526532759154916390213032109051543182319031213032109153215360525391439193518541503121303210819391532153549153919351) = box18909_9_gram4_run96 :=
  run_from_eq row18909Orientation.signs 32 89 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b265765364539253653221303210639585946194759381939853215361526532759154916390213032109051543182319031213032109153215360525391439193518541503121303210819391532153549153919351 box18909_9_gram4_run0_eq (run_from_eq row18909Orientation.signs 32 57 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b2657653645392536532213032106395859461947593 box18909_9_gram4_run32_eq (run_from_eq row18909Orientation.signs 32 25 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143 box18909_9_gram4_run64_eq (box18909_9_gram4_run96_eq)))

def box18909_9_gram4 : Tree 12 := .close 121 0x20b8b298b09898b692b682b680b6b296b986b28686959865b265b0849084608498538653645392538253b0438052b342b042853265324361b0618541b48082403210b598b498b19898b685b682b642962196b986b486927686959865b265b06585946184b183726398539253425385438143b562b362b062653260325391436193514351425140518541603132105496b29686957695649563956195b265765364539253653221303210639585946194759381939853215361526532759154916390213032109051543182319031213032109153215360525391439193518541503121303210819391532153549153919351
private theorem box18909_9_gram4_checked : box18909_9_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram4_run (by decide +kernel)

private theorem box18909_9_gram5_run : box18909_9_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram3_right

private def box18909_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram3_right 0 0 3 9 (-138438493731569) false).map Grid.toRows)
private def box18909_9_gram5_left : Option (Grid 12) := box18909_9_gram5_leftRows.map Grid.ofRows
private theorem box18909_9_gram5_left_eq : splitChild? row18909Orientation.signs box18909_9_gram3_right 0 0 3 9 (-138438493731569) false = box18909_9_gram5_left := by decide +kernel

private def box18909_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram3_right 0 0 3 9 (-138438493731569) true).map Grid.toRows)
private def box18909_9_gram5_right : Option (Grid 12) := box18909_9_gram5_rightRows.map Grid.ofRows
private theorem box18909_9_gram5_right_eq : splitChild? row18909Orientation.signs box18909_9_gram3_right 0 0 3 9 (-138438493731569) true = box18909_9_gram5_right := by decide +kernel

private def box18909_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram5_left.bind (run row18909Orientation.signs 5 0x93515031539193519531))).map Grid.toRows)
private def box18909_9_gram6_run0 : Option (Grid 12) := box18909_9_gram6_run0Rows.map Grid.ofRows
private theorem box18909_9_gram6_run0_eq : (box18909_9_gram5_left.bind (run row18909Orientation.signs 5 0x93515031539193519531)) = box18909_9_gram6_run0 := by decide +kernel

private theorem box18909_9_gram6_run : box18909_9_gram5_left.bind (run row18909Orientation.signs 5 0x93515031539193519531) = box18909_9_gram6_run0 :=
  box18909_9_gram6_run0_eq

private def box18909_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram6_run0 0 0 1 9 (45761182542953) false).map Grid.toRows)
private def box18909_9_gram6_left : Option (Grid 12) := box18909_9_gram6_leftRows.map Grid.ofRows
private theorem box18909_9_gram6_left_eq : splitChild? row18909Orientation.signs box18909_9_gram6_run0 0 0 1 9 (45761182542953) false = box18909_9_gram6_left := by decide +kernel

private def box18909_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram6_run0 0 0 1 9 (45761182542953) true).map Grid.toRows)
private def box18909_9_gram6_right : Option (Grid 12) := box18909_9_gram6_rightRows.map Grid.ofRows
private theorem box18909_9_gram6_right_eq : splitChild? row18909Orientation.signs box18909_9_gram6_run0 0 0 1 9 (45761182542953) true = box18909_9_gram6_right := by decide +kernel

private def box18909_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram6_left.bind (run row18909Orientation.signs 32 0x5082852082b6869565328591b291b9615031b198b986869563956195b18498539253825361526532859163903210b498619421538143605253914391905198319031))).map Grid.toRows)
private def box18909_9_gram7_run0 : Option (Grid 12) := box18909_9_gram7_run0Rows.map Grid.ofRows
private theorem box18909_9_gram7_run0_eq : (box18909_9_gram6_left.bind (run row18909Orientation.signs 32 0x5082852082b6869565328591b291b9615031b198b986869563956195b18498539253825361526532859163903210b498619421538143605253914391905198319031)) = box18909_9_gram7_run0 := by decide +kernel

private def box18909_9_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram7_run0.bind (run row18909Orientation.signs 1 0x5082))).map Grid.toRows)
private def box18909_9_gram7_run32 : Option (Grid 12) := box18909_9_gram7_run32Rows.map Grid.ofRows
private theorem box18909_9_gram7_run32_eq : (box18909_9_gram7_run0.bind (run row18909Orientation.signs 1 0x5082)) = box18909_9_gram7_run32 := by decide +kernel

private theorem box18909_9_gram7_run : box18909_9_gram6_left.bind (run row18909Orientation.signs 33 0x5082852082b6869565328591b291b9615031b198b986869563956195b18498539253825361526532859163903210b498619421538143605253914391905198319031) = box18909_9_gram7_run32 :=
  run_from_eq row18909Orientation.signs 32 1 0x5082852082b6869565328591b291b9615031b198b986869563956195b18498539253825361526532859163903210b498619421538143605253914391905198319031 box18909_9_gram7_run0_eq (box18909_9_gram7_run32_eq)

def box18909_9_gram7 : Tree 12 := .close 33 0x5082852082b6869565328591b291b9615031b198b986869563956195b18498539253825361526532859163903210b498619421538143605253914391905198319031
private theorem box18909_9_gram7_checked : box18909_9_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram6_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram7_run (by decide +kernel)

private def box18909_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram6_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_9_gram8_run0 : Option (Grid 12) := box18909_9_gram8_run0Rows.map Grid.ofRows
private theorem box18909_9_gram8_run0_eq : (box18909_9_gram6_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_9_gram8_run0 := by decide +kernel

private theorem box18909_9_gram8_run : box18909_9_gram6_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_9_gram8_run0 :=
  box18909_9_gram8_run0_eq

def box18909_9_gram8 : Tree 12 := .close 1 0x9531
private theorem box18909_9_gram8_checked : box18909_9_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram8_run (by decide +kernel)

def box18909_9_gram6 : Tree 12 := .split 5 0x93515031539193519531 1 9 (45761182542953) box18909_9_gram7 box18909_9_gram8
private theorem box18909_9_gram6_checked : box18909_9_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram6_run box18909_9_gram6_left_eq box18909_9_gram6_right_eq box18909_9_gram7_checked box18909_9_gram8_checked

private theorem box18909_9_gram9_run : box18909_9_gram5_right.bind (run row18909Orientation.signs 0 0x0) = box18909_9_gram5_right :=
  run_from_zero row18909Orientation.signs 0 box18909_9_gram5_right

private def box18909_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram5_right 0 0 1 9 (45761182542953) false).map Grid.toRows)
private def box18909_9_gram9_left : Option (Grid 12) := box18909_9_gram9_leftRows.map Grid.ofRows
private theorem box18909_9_gram9_left_eq : splitChild? row18909Orientation.signs box18909_9_gram5_right 0 0 1 9 (45761182542953) false = box18909_9_gram9_left := by decide +kernel

private def box18909_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram5_right 0 0 1 9 (45761182542953) true).map Grid.toRows)
private def box18909_9_gram9_right : Option (Grid 12) := box18909_9_gram9_rightRows.map Grid.ofRows
private theorem box18909_9_gram9_right_eq : splitChild? row18909Orientation.signs box18909_9_gram5_right 0 0 1 9 (45761182542953) true = box18909_9_gram9_right := by decide +kernel

private def box18909_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram9_left.bind (run row18909Orientation.signs 15 0x865385916395814365326395615265328541639061945491439190519831))).map Grid.toRows)
private def box18909_9_gram10_run0 : Option (Grid 12) := box18909_9_gram10_run0Rows.map Grid.ofRows
private theorem box18909_9_gram10_run0_eq : (box18909_9_gram9_left.bind (run row18909Orientation.signs 15 0x865385916395814365326395615265328541639061945491439190519831)) = box18909_9_gram10_run0 := by decide +kernel

private theorem box18909_9_gram10_run : box18909_9_gram9_left.bind (run row18909Orientation.signs 15 0x865385916395814365326395615265328541639061945491439190519831) = box18909_9_gram10_run0 :=
  box18909_9_gram10_run0_eq

private def box18909_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram10_run0 0 0 5 9 (41156579812635) false).map Grid.toRows)
private def box18909_9_gram10_left : Option (Grid 12) := box18909_9_gram10_leftRows.map Grid.ofRows
private theorem box18909_9_gram10_left_eq : splitChild? row18909Orientation.signs box18909_9_gram10_run0 0 0 5 9 (41156579812635) false = box18909_9_gram10_left := by decide +kernel

private def box18909_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram10_run0 0 0 5 9 (41156579812635) true).map Grid.toRows)
private def box18909_9_gram10_right : Option (Grid 12) := box18909_9_gram10_rightRows.map Grid.ofRows
private theorem box18909_9_gram10_right_eq : splitChild? row18909Orientation.signs box18909_9_gram10_run0 0 0 5 9 (41156579812635) true = box18909_9_gram10_right := by decide +kernel

private def box18909_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram10_left.bind (run row18909Orientation.signs 32 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a19598658194215365328591a97121303210a195986521538591a971a195986581948591a971a195a965986565328591213032108695215321303210985364532153859154915391))).map Grid.toRows)
private def box18909_9_gram11_run0 : Option (Grid 12) := box18909_9_gram11_run0Rows.map Grid.ofRows
private theorem box18909_9_gram11_run0_eq : (box18909_9_gram10_left.bind (run row18909Orientation.signs 32 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a19598658194215365328591a97121303210a195986521538591a971a195986581948591a971a195a965986565328591213032108695215321303210985364532153859154915391)) = box18909_9_gram11_run0 := by decide +kernel

private def box18909_9_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram11_run0.bind (run row18909Orientation.signs 32 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a195986581942153))).map Grid.toRows)
private def box18909_9_gram11_run32 : Option (Grid 12) := box18909_9_gram11_run32Rows.map Grid.ofRows
private theorem box18909_9_gram11_run32_eq : (box18909_9_gram11_run0.bind (run row18909Orientation.signs 32 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a195986581942153)) = box18909_9_gram11_run32 := by decide +kernel

private def box18909_9_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram11_run32.bind (run row18909Orientation.signs 32 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496))).map Grid.toRows)
private def box18909_9_gram11_run64 : Option (Grid 12) := box18909_9_gram11_run64Rows.map Grid.ofRows
private theorem box18909_9_gram11_run64_eq : (box18909_9_gram11_run32.bind (run row18909Orientation.signs 32 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496)) = box18909_9_gram11_run64 := by decide +kernel

private def box18909_9_gram11_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram11_run64.bind (run row18909Orientation.signs 7 0x86baa6b8b598a8b6869564956395))).map Grid.toRows)
private def box18909_9_gram11_run96 : Option (Grid 12) := box18909_9_gram11_run96Rows.map Grid.ofRows
private theorem box18909_9_gram11_run96_eq : (box18909_9_gram11_run64.bind (run row18909Orientation.signs 7 0x86baa6b8b598a8b6869564956395)) = box18909_9_gram11_run96 := by decide +kernel

private theorem box18909_9_gram11_run : box18909_9_gram10_left.bind (run row18909Orientation.signs 103 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a19598658194215365328591a97121303210a195986521538591a971a195986581948591a971a195a965986565328591213032108695215321303210985364532153859154915391) = box18909_9_gram11_run96 :=
  run_from_eq row18909Orientation.signs 32 71 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a19598658194215365328591a97121303210a195986521538591a971a195986581948591a971a195a965986565328591213032108695215321303210985364532153859154915391 box18909_9_gram11_run0_eq (run_from_eq row18909Orientation.signs 32 39 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a195986581942153 box18909_9_gram11_run32_eq (run_from_eq row18909Orientation.signs 32 7 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496 box18909_9_gram11_run64_eq (box18909_9_gram11_run96_eq)))

private def box18909_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram11_run96 0 0 3 9 (-119251645919960) false).map Grid.toRows)
private def box18909_9_gram11_left : Option (Grid 12) := box18909_9_gram11_leftRows.map Grid.ofRows
private theorem box18909_9_gram11_left_eq : splitChild? row18909Orientation.signs box18909_9_gram11_run96 0 0 3 9 (-119251645919960) false = box18909_9_gram11_left := by decide +kernel

private def box18909_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram11_run96 0 0 3 9 (-119251645919960) true).map Grid.toRows)
private def box18909_9_gram11_right : Option (Grid 12) := box18909_9_gram11_rightRows.map Grid.ofRows
private theorem box18909_9_gram11_right_eq : splitChild? row18909Orientation.signs box18909_9_gram11_run96 0 0 3 9 (-119251645919960) true = box18909_9_gram11_right := by decide +kernel

private def box18909_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram11_left.bind (run row18909Orientation.signs 22 0x8653653285919861321086ba85a9a6b86397a8b62196a8958695639561959865618492536532a6915391a971))).map Grid.toRows)
private def box18909_9_gram12_run0 : Option (Grid 12) := box18909_9_gram12_run0Rows.map Grid.ofRows
private theorem box18909_9_gram12_run0_eq : (box18909_9_gram11_left.bind (run row18909Orientation.signs 22 0x8653653285919861321086ba85a9a6b86397a8b62196a8958695639561959865618492536532a6915391a971)) = box18909_9_gram12_run0 := by decide +kernel

private theorem box18909_9_gram12_run : box18909_9_gram11_left.bind (run row18909Orientation.signs 22 0x8653653285919861321086ba85a9a6b86397a8b62196a8958695639561959865618492536532a6915391a971) = box18909_9_gram12_run0 :=
  box18909_9_gram12_run0_eq

def box18909_9_gram12 : Tree 12 := .close 22 0x8653653285919861321086ba85a9a6b86397a8b62196a8958695639561959865618492536532a6915391a971
private theorem box18909_9_gram12_checked : box18909_9_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram12_run (by decide +kernel)

private def box18909_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram11_right.bind (run row18909Orientation.signs 26 0x8163813282312130321086baa6b8a8b682b6b2962196a895869563959865b26585946184816492536532a69185915391a9713210))).map Grid.toRows)
private def box18909_9_gram13_run0 : Option (Grid 12) := box18909_9_gram13_run0Rows.map Grid.ofRows
private theorem box18909_9_gram13_run0_eq : (box18909_9_gram11_right.bind (run row18909Orientation.signs 26 0x8163813282312130321086baa6b8a8b682b6b2962196a895869563959865b26585946184816492536532a69185915391a9713210)) = box18909_9_gram13_run0 := by decide +kernel

private theorem box18909_9_gram13_run : box18909_9_gram11_right.bind (run row18909Orientation.signs 26 0x8163813282312130321086baa6b8a8b682b6b2962196a895869563959865b26585946184816492536532a69185915391a9713210) = box18909_9_gram13_run0 :=
  box18909_9_gram13_run0_eq

def box18909_9_gram13 : Tree 12 := .close 26 0x8163813282312130321086baa6b8a8b682b6b2962196a895869563959865b26585946184816492536532a69185915391a9713210
private theorem box18909_9_gram13_checked : box18909_9_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram13_run (by decide +kernel)

def box18909_9_gram11 : Tree 12 := .split 103 0x86baa6b8b598a8b6869564956395a19598658594819421536532a891a6918591a97121303210a6b8a8b65496b9868695a195619598658594819421536532a891a6918591a9713210a6b8a8b65496a8958695a195619598658594819421536532a6918591a971a671213032105496a19561959865a971a1958591a971a195986581948591a971a19598658194215365328591a97121303210a195986521538591a971a195986581948591a971a195a965986565328591213032108695215321303210985364532153859154915391 3 9 (-119251645919960) box18909_9_gram12 box18909_9_gram13
private theorem box18909_9_gram11_checked : box18909_9_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram10_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram11_run box18909_9_gram11_left_eq box18909_9_gram11_right_eq box18909_9_gram12_checked box18909_9_gram13_checked

private def box18909_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram10_right.bind (run row18909Orientation.signs 19 0xa195a093a052a971a251a395a195a971a195a97185414380a195a9714051a1956195a9655491))).map Grid.toRows)
private def box18909_9_gram14_run0 : Option (Grid 12) := box18909_9_gram14_run0Rows.map Grid.ofRows
private theorem box18909_9_gram14_run0_eq : (box18909_9_gram10_right.bind (run row18909Orientation.signs 19 0xa195a093a052a971a251a395a195a971a195a97185414380a195a9714051a1956195a9655491)) = box18909_9_gram14_run0 := by decide +kernel

private theorem box18909_9_gram14_run : box18909_9_gram10_right.bind (run row18909Orientation.signs 19 0xa195a093a052a971a251a395a195a971a195a97185414380a195a9714051a1956195a9655491) = box18909_9_gram14_run0 :=
  box18909_9_gram14_run0_eq

private def box18909_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram14_run0 0 0 3 9 (-119251645919960) false).map Grid.toRows)
private def box18909_9_gram14_left : Option (Grid 12) := box18909_9_gram14_leftRows.map Grid.ofRows
private theorem box18909_9_gram14_left_eq : splitChild? row18909Orientation.signs box18909_9_gram14_run0 0 0 3 9 (-119251645919960) false = box18909_9_gram14_left := by decide +kernel

private def box18909_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_9_gram14_run0 0 0 3 9 (-119251645919960) true).map Grid.toRows)
private def box18909_9_gram14_right : Option (Grid 12) := box18909_9_gram14_rightRows.map Grid.ofRows
private theorem box18909_9_gram14_right_eq : splitChild? row18909Orientation.signs box18909_9_gram14_run0 0 0 3 9 (-119251645919960) true = box18909_9_gram14_right := by decide +kernel

private def box18909_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram14_left.bind (run row18909Orientation.signs 32 0x85638653653285919861324086ba85a9a6b85397a8b6429692a586956395926398534253653275a1a891a6918591a971321063975397429692a5a195619564937193985321538143653275a1859153914391a9719831))).map Grid.toRows)
private def box18909_9_gram15_run0 : Option (Grid 12) := box18909_9_gram15_run0Rows.map Grid.ofRows
private theorem box18909_9_gram15_run0_eq : (box18909_9_gram14_left.bind (run row18909Orientation.signs 32 0x85638653653285919861324086ba85a9a6b85397a8b6429692a586956395926398534253653275a1a891a6918591a971321063975397429692a5a195619564937193985321538143653275a1859153914391a9719831)) = box18909_9_gram15_run0 := by decide +kernel

private def box18909_9_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram15_run0.bind (run row18909Orientation.signs 11 0x85638653653285919861324086ba85a9a6b85397a8b6))).map Grid.toRows)
private def box18909_9_gram15_run32 : Option (Grid 12) := box18909_9_gram15_run32Rows.map Grid.ofRows
private theorem box18909_9_gram15_run32_eq : (box18909_9_gram15_run0.bind (run row18909Orientation.signs 11 0x85638653653285919861324086ba85a9a6b85397a8b6)) = box18909_9_gram15_run32 := by decide +kernel

private theorem box18909_9_gram15_run : box18909_9_gram14_left.bind (run row18909Orientation.signs 43 0x85638653653285919861324086ba85a9a6b85397a8b6429692a586956395926398534253653275a1a891a6918591a971321063975397429692a5a195619564937193985321538143653275a1859153914391a9719831) = box18909_9_gram15_run32 :=
  run_from_eq row18909Orientation.signs 32 11 0x85638653653285919861324086ba85a9a6b85397a8b6429692a586956395926398534253653275a1a891a6918591a971321063975397429692a5a195619564937193985321538143653275a1859153914391a9719831 box18909_9_gram15_run0_eq (box18909_9_gram15_run32_eq)

def box18909_9_gram15 : Tree 12 := .close 43 0x85638653653285919861324086ba85a9a6b85397a8b6429692a586956395926398534253653275a1a891a6918591a971321063975397429692a5a195619564937193985321538143653275a1859153914391a9719831
private theorem box18909_9_gram15_checked : box18909_9_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_9_gram15_run (by decide +kernel)

private def box18909_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram14_right.bind (run row18909Orientation.signs 32 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695a195619598532153653275a1a891a691a971a0312130321086ba5397a8b68695a19598532153653275a1a891a691a9715397a19575a1a971a19571939853a971))).map Grid.toRows)
private def box18909_9_gram16_run0 : Option (Grid 12) := box18909_9_gram16_run0Rows.map Grid.ofRows
private theorem box18909_9_gram16_run0_eq : (box18909_9_gram14_right.bind (run row18909Orientation.signs 32 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695a195619598532153653275a1a891a691a971a0312130321086ba5397a8b68695a19598532153653275a1a891a691a9715397a19575a1a971a19571939853a971)) = box18909_9_gram16_run0 := by decide +kernel

private def box18909_9_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram16_run0.bind (run row18909Orientation.signs 32 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695))).map Grid.toRows)
private def box18909_9_gram16_run32 : Option (Grid 12) := box18909_9_gram16_run32Rows.map Grid.ofRows
private theorem box18909_9_gram16_run32_eq : (box18909_9_gram16_run0.bind (run row18909Orientation.signs 32 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695)) = box18909_9_gram16_run32 := by decide +kernel

private def box18909_9_gram16_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram16_run32.bind (run row18909Orientation.signs 11 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9))).map Grid.toRows)
private def box18909_9_gram16_run64 : Option (Grid 12) := box18909_9_gram16_run64Rows.map Grid.ofRows
private theorem box18909_9_gram16_run64_eq : (box18909_9_gram16_run32.bind (run row18909Orientation.signs 11 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9)) = box18909_9_gram16_run64 := by decide +kernel

private theorem box18909_9_gram16_run : box18909_9_gram14_right.bind (run row18909Orientation.signs 75 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695a195619598532153653275a1a891a691a971a0312130321086ba5397a8b68695a19598532153653275a1a891a691a9715397a19575a1a971a19571939853a971) = box18909_9_gram16_run64 :=
  run_from_eq row18909Orientation.signs 32 43 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695a195619598532153653275a1a891a691a971a0312130321086ba5397a8b68695a19598532153653275a1a891a691a9715397a19575a1a971a19571939853a971 box18909_9_gram16_run0_eq (run_from_eq row18909Orientation.signs 32 11 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695 box18909_9_gram16_run32_eq (box18909_9_gram16_run64_eq))

def box18909_9_gram16 : Tree 12 := .close 75 0xa680a86086baa6b860a8a8b6a8958695986586ba85a9a8b68695a05265326032a891a691a971a251321086ba85a95397a8b686956395a195619598532153653275a1a891a691a9712130321086ba85a95397a8b68695a195619598532153653275a1a891a691a971a0312130321086ba5397a8b68695a19598532153653275a1a891a691a9715397a19575a1a971a19571939853a971
private theorem box18909_9_gram16_checked : box18909_9_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram16_run (by decide +kernel)

def box18909_9_gram14 : Tree 12 := .split 19 0xa195a093a052a971a251a395a195a971a195a97185414380a195a9714051a1956195a9655491 3 9 (-119251645919960) box18909_9_gram15 box18909_9_gram16
private theorem box18909_9_gram14_checked : box18909_9_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram14_run box18909_9_gram14_left_eq box18909_9_gram14_right_eq box18909_9_gram15_checked box18909_9_gram16_checked

def box18909_9_gram10 : Tree 12 := .split 15 0x865385916395814365326395615265328541639061945491439190519831 5 9 (41156579812635) box18909_9_gram11 box18909_9_gram14
private theorem box18909_9_gram10_checked : box18909_9_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram10_run box18909_9_gram10_left_eq box18909_9_gram10_right_eq box18909_9_gram11_checked box18909_9_gram14_checked

private def box18909_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram9_right.bind (run row18909Orientation.signs 17 0x65326591632121303210219663956195619464539253615265326390549143919051))).map Grid.toRows)
private def box18909_9_gram17_run0 : Option (Grid 12) := box18909_9_gram17_run0Rows.map Grid.ofRows
private theorem box18909_9_gram17_run0_eq : (box18909_9_gram9_right.bind (run row18909Orientation.signs 17 0x65326591632121303210219663956195619464539253615265326390549143919051)) = box18909_9_gram17_run0 := by decide +kernel

private theorem box18909_9_gram17_run : box18909_9_gram9_right.bind (run row18909Orientation.signs 17 0x65326591632121303210219663956195619464539253615265326390549143919051) = box18909_9_gram17_run0 :=
  box18909_9_gram17_run0_eq

def box18909_9_gram17 : Tree 12 := .close 17 0x65326591632121303210219663956195619464539253615265326390549143919051
private theorem box18909_9_gram17_checked : box18909_9_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram17_run (by decide +kernel)

def box18909_9_gram9 : Tree 12 := .split 0 0x0 1 9 (45761182542953) box18909_9_gram10 box18909_9_gram17
private theorem box18909_9_gram9_checked : box18909_9_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram9_run box18909_9_gram9_left_eq box18909_9_gram9_right_eq box18909_9_gram10_checked box18909_9_gram17_checked

def box18909_9_gram5 : Tree 12 := .split 0 0x0 3 9 (-138438493731569) box18909_9_gram6 box18909_9_gram9
private theorem box18909_9_gram5_checked : box18909_9_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_9_gram5_run box18909_9_gram5_left_eq box18909_9_gram5_right_eq box18909_9_gram6_checked box18909_9_gram9_checked

def box18909_9_gram3 : Tree 12 := .split 0 0x0 5 9 (19257673100776) box18909_9_gram4 box18909_9_gram5
private theorem box18909_9_gram3_checked : box18909_9_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram3_run box18909_9_gram3_left_eq box18909_9_gram3_right_eq box18909_9_gram4_checked box18909_9_gram5_checked

private def box18909_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_9_gram2_right.bind (run row18909Orientation.signs 19 0x6354645365436392653254915391439193516390321092539153215390535391935190519531))).map Grid.toRows)
private def box18909_9_gram18_run0 : Option (Grid 12) := box18909_9_gram18_run0Rows.map Grid.ofRows
private theorem box18909_9_gram18_run0_eq : (box18909_9_gram2_right.bind (run row18909Orientation.signs 19 0x6354645365436392653254915391439193516390321092539153215390535391935190519531)) = box18909_9_gram18_run0 := by decide +kernel

private theorem box18909_9_gram18_run : box18909_9_gram2_right.bind (run row18909Orientation.signs 19 0x6354645365436392653254915391439193516390321092539153215390535391935190519531) = box18909_9_gram18_run0 :=
  box18909_9_gram18_run0_eq

def box18909_9_gram18 : Tree 12 := .close 19 0x6354645365436392653254915391439193516390321092539153215390535391935190519531
private theorem box18909_9_gram18_checked : box18909_9_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_9_gram18_run (by decide +kernel)

def box18909_9_gram2 : Tree 12 := .split 4 0xa397639791539531 1 9 (68204958223993) box18909_9_gram3 box18909_9_gram18
theorem box18909_9_gram2_checked : box18909_9_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_9_gram2_run box18909_9_gram2_left_eq box18909_9_gram2_right_eq box18909_9_gram3_checked box18909_9_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
