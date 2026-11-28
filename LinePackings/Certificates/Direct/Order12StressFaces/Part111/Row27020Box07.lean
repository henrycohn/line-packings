module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27020Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27020 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27020_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27020Pattern row27020Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box27020_7_start : Option (Grid 12) := box27020_7_startRows.map Grid.ofRows
private theorem box27020_7_start_eq : (some (angleStart row27020Pattern row27020Cuts (206373934487043, 206743370393976))) = box27020_7_start := by decide +kernel

private def box27020_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_start.bind (run row27020Orientation.signs 21 0xb495541032109341504150212150915454915041502121507395b195719592759154a152615254918271))).map Grid.toRows)
private def box27020_7_gram0_run0 : Option (Grid 12) := box27020_7_gram0_run0Rows.map Grid.ofRows
private theorem box27020_7_gram0_run0_eq : (box27020_7_start.bind (run row27020Orientation.signs 21 0xb495541032109341504150212150915454915041502121507395b195719592759154a152615254918271)) = box27020_7_gram0_run0 := by decide +kernel

private theorem box27020_7_gram0_run : box27020_7_start.bind (run row27020Orientation.signs 21 0xb495541032109341504150212150915454915041502121507395b195719592759154a152615254918271) = box27020_7_gram0_run0 :=
  box27020_7_gram0_run0_eq

private def box27020_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram0_run0 0 0 1 7 (-115026430415028) false).map Grid.toRows)
private def box27020_7_gram0_left : Option (Grid 12) := box27020_7_gram0_leftRows.map Grid.ofRows
private theorem box27020_7_gram0_left_eq : splitChild? row27020Orientation.signs box27020_7_gram0_run0 0 0 1 7 (-115026430415028) false = box27020_7_gram0_left := by decide +kernel

private def box27020_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram0_run0 0 0 1 7 (-115026430415028) true).map Grid.toRows)
private def box27020_7_gram0_right : Option (Grid 12) := box27020_7_gram0_rightRows.map Grid.ofRows
private theorem box27020_7_gram0_right_eq : splitChild? row27020Orientation.signs box27020_7_gram0_run0 0 0 1 7 (-115026430415028) true = box27020_7_gram0_right := by decide +kernel

private def box27020_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram0_left.bind (run row27020Orientation.signs 32 0x321021a992b63295b2539143935292a196819341213092b63295b394b25392539143b372935298a193413210b597b394975391439352934173412130321092a621a5a17591439352321061b896a7a287b18792a6b286a28671a521a5a175a781827132717451))).map Grid.toRows)
private def box27020_7_gram1_run0 : Option (Grid 12) := box27020_7_gram1_run0Rows.map Grid.ofRows
private theorem box27020_7_gram1_run0_eq : (box27020_7_gram0_left.bind (run row27020Orientation.signs 32 0x321021a992b63295b2539143935292a196819341213092b63295b394b25392539143b372935298a193413210b597b394975391439352934173412130321092a621a5a17591439352321061b896a7a287b18792a6b286a28671a521a5a175a781827132717451)) = box27020_7_gram1_run0 := by decide +kernel

private def box27020_7_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram1_run0.bind (run row27020Orientation.signs 19 0x321021a992b63295b2539143935292a196819341213092b63295b394b25392539143b3729352))).map Grid.toRows)
private def box27020_7_gram1_run32 : Option (Grid 12) := box27020_7_gram1_run32Rows.map Grid.ofRows
private theorem box27020_7_gram1_run32_eq : (box27020_7_gram1_run0.bind (run row27020Orientation.signs 19 0x321021a992b63295b2539143935292a196819341213092b63295b394b25392539143b3729352)) = box27020_7_gram1_run32 := by decide +kernel

private theorem box27020_7_gram1_run : box27020_7_gram0_left.bind (run row27020Orientation.signs 51 0x321021a992b63295b2539143935292a196819341213092b63295b394b25392539143b372935298a193413210b597b394975391439352934173412130321092a621a5a17591439352321061b896a7a287b18792a6b286a28671a521a5a175a781827132717451) = box27020_7_gram1_run32 :=
  run_from_eq row27020Orientation.signs 32 19 0x321021a992b63295b2539143935292a196819341213092b63295b394b25392539143b372935298a193413210b597b394975391439352934173412130321092a621a5a17591439352321061b896a7a287b18792a6b286a28671a521a5a175a781827132717451 box27020_7_gram1_run0_eq (box27020_7_gram1_run32_eq)

def box27020_7_gram1 : Tree 12 := .close 51 0x321021a992b63295b2539143935292a196819341213092b63295b394b25392539143b372935298a193413210b597b394975391439352934173412130321092a621a5a17591439352321061b896a7a287b18792a6b286a28671a521a5a175a781827132717451
private theorem box27020_7_gram1_checked : box27020_7_gram1.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram0_left = true :=
  Tree.checkToFrom_close_eq box27020_7_gram1_run (by decide +kernel)

private theorem box27020_7_gram2_run : box27020_7_gram0_right.bind (run row27020Orientation.signs 0 0x0) = box27020_7_gram0_right :=
  run_from_zero row27020Orientation.signs 0 box27020_7_gram0_right

private def box27020_7_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram0_right 0 0 3 7 (99952769029779) false).map Grid.toRows)
private def box27020_7_gram2_left : Option (Grid 12) := box27020_7_gram2_leftRows.map Grid.ofRows
private theorem box27020_7_gram2_left_eq : splitChild? row27020Orientation.signs box27020_7_gram0_right 0 0 3 7 (99952769029779) false = box27020_7_gram2_left := by decide +kernel

private def box27020_7_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram0_right 0 0 3 7 (99952769029779) true).map Grid.toRows)
private def box27020_7_gram2_right : Option (Grid 12) := box27020_7_gram2_rightRows.map Grid.ofRows
private theorem box27020_7_gram2_right_eq : splitChild? row27020Orientation.signs box27020_7_gram0_right 0 0 3 7 (99952769029779) true = box27020_7_gram2_right := by decide +kernel

private def box27020_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram2_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_7_gram3_run0 : Option (Grid 12) := box27020_7_gram3_run0Rows.map Grid.ofRows
private theorem box27020_7_gram3_run0_eq : (box27020_7_gram2_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_7_gram3_run0 := by decide +kernel

private theorem box27020_7_gram3_run : box27020_7_gram2_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_7_gram3_run0 :=
  box27020_7_gram3_run0_eq

private def box27020_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram3_run0 0 0 1 7 (-69426919148979) false).map Grid.toRows)
private def box27020_7_gram3_left : Option (Grid 12) := box27020_7_gram3_leftRows.map Grid.ofRows
private theorem box27020_7_gram3_left_eq : splitChild? row27020Orientation.signs box27020_7_gram3_run0 0 0 1 7 (-69426919148979) false = box27020_7_gram3_left := by decide +kernel

private def box27020_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram3_run0 0 0 1 7 (-69426919148979) true).map Grid.toRows)
private def box27020_7_gram3_right : Option (Grid 12) := box27020_7_gram3_rightRows.map Grid.ofRows
private theorem box27020_7_gram3_right_eq : splitChild? row27020Orientation.signs box27020_7_gram3_run0 0 0 1 7 (-69426919148979) true = box27020_7_gram3_right := by decide +kernel

private def box27020_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram3_left.bind (run row27020Orientation.signs 4 0x96a7b187a7817451))).map Grid.toRows)
private def box27020_7_gram4_run0 : Option (Grid 12) := box27020_7_gram4_run0Rows.map Grid.ofRows
private theorem box27020_7_gram4_run0_eq : (box27020_7_gram3_left.bind (run row27020Orientation.signs 4 0x96a7b187a7817451)) = box27020_7_gram4_run0 := by decide +kernel

private theorem box27020_7_gram4_run : box27020_7_gram3_left.bind (run row27020Orientation.signs 4 0x96a7b187a7817451) = box27020_7_gram4_run0 :=
  box27020_7_gram4_run0_eq

private def box27020_7_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram4_run0 0 0 3 7 (60549685251279) false).map Grid.toRows)
private def box27020_7_gram4_left : Option (Grid 12) := box27020_7_gram4_leftRows.map Grid.ofRows
private theorem box27020_7_gram4_left_eq : splitChild? row27020Orientation.signs box27020_7_gram4_run0 0 0 3 7 (60549685251279) false = box27020_7_gram4_left := by decide +kernel

private def box27020_7_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram4_run0 0 0 3 7 (60549685251279) true).map Grid.toRows)
private def box27020_7_gram4_right : Option (Grid 12) := box27020_7_gram4_rightRows.map Grid.ofRows
private theorem box27020_7_gram4_right_eq : splitChild? row27020Orientation.signs box27020_7_gram4_run0 0 0 3 7 (60549685251279) true = box27020_7_gram4_right := by decide +kernel

private def box27020_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram4_left.bind (run row27020Orientation.signs 1 0xb387))).map Grid.toRows)
private def box27020_7_gram5_run0 : Option (Grid 12) := box27020_7_gram5_run0Rows.map Grid.ofRows
private theorem box27020_7_gram5_run0_eq : (box27020_7_gram4_left.bind (run row27020Orientation.signs 1 0xb387)) = box27020_7_gram5_run0 := by decide +kernel

private theorem box27020_7_gram5_run : box27020_7_gram4_left.bind (run row27020Orientation.signs 1 0xb387) = box27020_7_gram5_run0 :=
  box27020_7_gram5_run0_eq

private def box27020_7_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram5_run0 0 0 1 7 (-92226674782004) false).map Grid.toRows)
private def box27020_7_gram5_left : Option (Grid 12) := box27020_7_gram5_leftRows.map Grid.ofRows
private theorem box27020_7_gram5_left_eq : splitChild? row27020Orientation.signs box27020_7_gram5_run0 0 0 1 7 (-92226674782004) false = box27020_7_gram5_left := by decide +kernel

private def box27020_7_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram5_run0 0 0 1 7 (-92226674782004) true).map Grid.toRows)
private def box27020_7_gram5_right : Option (Grid 12) := box27020_7_gram5_rightRows.map Grid.ofRows
private theorem box27020_7_gram5_right_eq : splitChild? row27020Orientation.signs box27020_7_gram5_run0 0 0 1 7 (-92226674782004) true = box27020_7_gram5_right := by decide +kernel

private def box27020_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram5_left.bind (run row27020Orientation.signs 14 0x3210215092a6b174b471934196a7b187a2869154a781547182717431))).map Grid.toRows)
private def box27020_7_gram6_run0 : Option (Grid 12) := box27020_7_gram6_run0Rows.map Grid.ofRows
private theorem box27020_7_gram6_run0_eq : (box27020_7_gram5_left.bind (run row27020Orientation.signs 14 0x3210215092a6b174b471934196a7b187a2869154a781547182717431)) = box27020_7_gram6_run0 := by decide +kernel

private theorem box27020_7_gram6_run : box27020_7_gram5_left.bind (run row27020Orientation.signs 14 0x3210215092a6b174b471934196a7b187a2869154a781547182717431) = box27020_7_gram6_run0 :=
  box27020_7_gram6_run0_eq

private def box27020_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram6_run0 0 0 3 7 (40848143362029) false).map Grid.toRows)
private def box27020_7_gram6_left : Option (Grid 12) := box27020_7_gram6_leftRows.map Grid.ofRows
private theorem box27020_7_gram6_left_eq : splitChild? row27020Orientation.signs box27020_7_gram6_run0 0 0 3 7 (40848143362029) false = box27020_7_gram6_left := by decide +kernel

private def box27020_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram6_run0 0 0 3 7 (40848143362029) true).map Grid.toRows)
private def box27020_7_gram6_right : Option (Grid 12) := box27020_7_gram6_rightRows.map Grid.ofRows
private theorem box27020_7_gram6_right_eq : splitChild? row27020Orientation.signs box27020_7_gram6_run0 0 0 3 7 (40848143362029) true = box27020_7_gram6_right := by decide +kernel

private def box27020_7_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram6_left.bind (run row27020Orientation.signs 23 0x312032b721b7b394b253935293415341b4313270b597b387b394b174917497539352b47154715371974174317031))).map Grid.toRows)
private def box27020_7_gram7_run0 : Option (Grid 12) := box27020_7_gram7_run0Rows.map Grid.ofRows
private theorem box27020_7_gram7_run0_eq : (box27020_7_gram6_left.bind (run row27020Orientation.signs 23 0x312032b721b7b394b253935293415341b4313270b597b387b394b174917497539352b47154715371974174317031)) = box27020_7_gram7_run0 := by decide +kernel

private theorem box27020_7_gram7_run : box27020_7_gram6_left.bind (run row27020Orientation.signs 23 0x312032b721b7b394b253935293415341b4313270b597b387b394b174917497539352b47154715371974174317031) = box27020_7_gram7_run0 :=
  box27020_7_gram7_run0_eq

def box27020_7_gram7 : Tree 12 := .close 23 0x312032b721b7b394b253935293415341b4313270b597b387b394b174917497539352b47154715371974174317031
private theorem box27020_7_gram7_checked : box27020_7_gram7.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram6_left = true :=
  Tree.checkToFrom_close_eq box27020_7_gram7_run (by decide +kernel)

private def box27020_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram6_right.bind (run row27020Orientation.signs 32 0x41b3b453b143b472b372b172b152b281b47132714231b540b130213042b732b7b597b394b0549753b453b253b053b072b3529352b051504192b6b394b174b2535491b47193413210b597b394b17491744283b5738473217397539352b471537174317031))).map Grid.toRows)
private def box27020_7_gram8_run0 : Option (Grid 12) := box27020_7_gram8_run0Rows.map Grid.ofRows
private theorem box27020_7_gram8_run0_eq : (box27020_7_gram6_right.bind (run row27020Orientation.signs 32 0x41b3b453b143b472b372b172b152b281b47132714231b540b130213042b732b7b597b394b0549753b453b253b053b072b3529352b051504192b6b394b174b2535491b47193413210b597b394b17491744283b5738473217397539352b471537174317031)) = box27020_7_gram8_run0 := by decide +kernel

private def box27020_7_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram8_run0.bind (run row27020Orientation.signs 18 0x41b3b453b143b472b372b172b152b281b47132714231b540b130213042b732b7b597b394))).map Grid.toRows)
private def box27020_7_gram8_run32 : Option (Grid 12) := box27020_7_gram8_run32Rows.map Grid.ofRows
private theorem box27020_7_gram8_run32_eq : (box27020_7_gram8_run0.bind (run row27020Orientation.signs 18 0x41b3b453b143b472b372b172b152b281b47132714231b540b130213042b732b7b597b394)) = box27020_7_gram8_run32 := by decide +kernel

private theorem box27020_7_gram8_run : box27020_7_gram6_right.bind (run row27020Orientation.signs 50 0x41b3b453b143b472b372b172b152b281b47132714231b540b130213042b732b7b597b394b0549753b453b253b053b072b3529352b051504192b6b394b174b2535491b47193413210b597b394b17491744283b5738473217397539352b471537174317031) = box27020_7_gram8_run32 :=
  run_from_eq row27020Orientation.signs 32 18 0x41b3b453b143b472b372b172b152b281b47132714231b540b130213042b732b7b597b394b0549753b453b253b053b072b3529352b051504192b6b394b174b2535491b47193413210b597b394b17491744283b5738473217397539352b471537174317031 box27020_7_gram8_run0_eq (box27020_7_gram8_run32_eq)

def box27020_7_gram8 : Tree 12 := .close 50 0x41b3b453b143b472b372b172b152b281b47132714231b540b130213042b732b7b597b394b0549753b453b253b053b072b3529352b051504192b6b394b174b2535491b47193413210b597b394b17491744283b5738473217397539352b471537174317031
private theorem box27020_7_gram8_checked : box27020_7_gram8.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram6_right = true :=
  Tree.checkToFrom_close_eq box27020_7_gram8_run (by decide +kernel)

def box27020_7_gram6 : Tree 12 := .split 14 0x3210215092a6b174b471934196a7b187a2869154a781547182717431 3 7 (40848143362029) box27020_7_gram7 box27020_7_gram8
private theorem box27020_7_gram6_checked : box27020_7_gram6.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram5_left = true :=
  Tree.checkToFrom_split_eq box27020_7_gram6_run box27020_7_gram6_left_eq box27020_7_gram6_right_eq box27020_7_gram7_checked box27020_7_gram8_checked

private def box27020_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram5_right.bind (run row27020Orientation.signs 21 0x54b0b450b540b597b054b072b281b4719751b05197415041b597b1749174547197517451974174317031))).map Grid.toRows)
private def box27020_7_gram9_run0 : Option (Grid 12) := box27020_7_gram9_run0Rows.map Grid.ofRows
private theorem box27020_7_gram9_run0_eq : (box27020_7_gram5_right.bind (run row27020Orientation.signs 21 0x54b0b450b540b597b054b072b281b4719751b05197415041b597b1749174547197517451974174317031)) = box27020_7_gram9_run0 := by decide +kernel

private theorem box27020_7_gram9_run : box27020_7_gram5_right.bind (run row27020Orientation.signs 21 0x54b0b450b540b597b054b072b281b4719751b05197415041b597b1749174547197517451974174317031) = box27020_7_gram9_run0 :=
  box27020_7_gram9_run0_eq

def box27020_7_gram9 : Tree 12 := .close 21 0x54b0b450b540b597b054b072b281b4719751b05197415041b597b1749174547197517451974174317031
private theorem box27020_7_gram9_checked : box27020_7_gram9.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram5_right = true :=
  Tree.checkToFrom_close_eq box27020_7_gram9_run (by decide +kernel)

def box27020_7_gram5 : Tree 12 := .split 1 0xb387 1 7 (-92226674782004) box27020_7_gram6 box27020_7_gram9
private theorem box27020_7_gram5_checked : box27020_7_gram5.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram4_left = true :=
  Tree.checkToFrom_split_eq box27020_7_gram5_run box27020_7_gram5_left_eq box27020_7_gram5_right_eq box27020_7_gram6_checked box27020_7_gram9_checked

private def box27020_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753))).map Grid.toRows)
private def box27020_7_gram10_run0 : Option (Grid 12) := box27020_7_gram10_run0Rows.map Grid.ofRows
private theorem box27020_7_gram10_run0_eq : (box27020_7_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753)) = box27020_7_gram10_run0 := by decide +kernel

private theorem box27020_7_gram10_run : box27020_7_gram4_right.bind (run row27020Orientation.signs 3 0xb375b5979753) = box27020_7_gram10_run0 :=
  box27020_7_gram10_run0_eq

private def box27020_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram10_run0 0 0 1 7 (-92226674782004) false).map Grid.toRows)
private def box27020_7_gram10_left : Option (Grid 12) := box27020_7_gram10_leftRows.map Grid.ofRows
private theorem box27020_7_gram10_left_eq : splitChild? row27020Orientation.signs box27020_7_gram10_run0 0 0 1 7 (-92226674782004) false = box27020_7_gram10_left := by decide +kernel

private def box27020_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram10_run0 0 0 1 7 (-92226674782004) true).map Grid.toRows)
private def box27020_7_gram10_right : Option (Grid 12) := box27020_7_gram10_rightRows.map Grid.ofRows
private theorem box27020_7_gram10_right_eq : splitChild? row27020Orientation.signs box27020_7_gram10_run0 0 0 1 7 (-92226674782004) true = box27020_7_gram10_right := by decide +kernel

private def box27020_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram10_left.bind (run row27020Orientation.signs 32 0x31949352915252715321213032b7b394b453b253b35293529341b59792b6b495b394b5739753b2539143b3529352934154103210b59792b6b495b3949753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7815471327174517431))).map Grid.toRows)
private def box27020_7_gram11_run0 : Option (Grid 12) := box27020_7_gram11_run0Rows.map Grid.ofRows
private theorem box27020_7_gram11_run0_eq : (box27020_7_gram10_left.bind (run row27020Orientation.signs 32 0x31949352915252715321213032b7b394b453b253b35293529341b59792b6b495b394b5739753b2539143b3529352934154103210b59792b6b495b3949753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7815471327174517431)) = box27020_7_gram11_run0 := by decide +kernel

private def box27020_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram11_run0.bind (run row27020Orientation.signs 22 0x31949352915252715321213032b7b394b453b253b35293529341b59792b6b495b394b5739753b2539143b352))).map Grid.toRows)
private def box27020_7_gram11_run32 : Option (Grid 12) := box27020_7_gram11_run32Rows.map Grid.ofRows
private theorem box27020_7_gram11_run32_eq : (box27020_7_gram11_run0.bind (run row27020Orientation.signs 22 0x31949352915252715321213032b7b394b453b253b35293529341b59792b6b495b394b5739753b2539143b352)) = box27020_7_gram11_run32 := by decide +kernel

private theorem box27020_7_gram11_run : box27020_7_gram10_left.bind (run row27020Orientation.signs 54 0x31949352915252715321213032b7b394b453b253b35293529341b59792b6b495b394b5739753b2539143b3529352934154103210b59792b6b495b3949753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7815471327174517431) = box27020_7_gram11_run32 :=
  run_from_eq row27020Orientation.signs 32 22 0x31949352915252715321213032b7b394b453b253b35293529341b59792b6b495b394b5739753b2539143b3529352934154103210b59792b6b495b3949753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7815471327174517431 box27020_7_gram11_run0_eq (box27020_7_gram11_run32_eq)

def box27020_7_gram11 : Tree 12 := .close 54 0x31949352915252715321213032b7b394b453b253b35293529341b59792b6b495b394b5739753b2539143b3529352934154103210b59792b6b495b3949753b2539143b3729352502121305410321092b6b2539341504150212130321096a791542173a7815471327174517431
private theorem box27020_7_gram11_checked : box27020_7_gram11.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box27020_7_gram11_run (by decide +kernel)

private def box27020_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram10_right.bind (run row27020Orientation.signs 5 0xb25332102150b051b175))).map Grid.toRows)
private def box27020_7_gram12_run0 : Option (Grid 12) := box27020_7_gram12_run0Rows.map Grid.ofRows
private theorem box27020_7_gram12_run0_eq : (box27020_7_gram10_right.bind (run row27020Orientation.signs 5 0xb25332102150b051b175)) = box27020_7_gram12_run0 := by decide +kernel

private theorem box27020_7_gram12_run : box27020_7_gram10_right.bind (run row27020Orientation.signs 5 0xb25332102150b051b175) = box27020_7_gram12_run0 :=
  box27020_7_gram12_run0_eq

private def box27020_7_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram12_run0 0 0 3 7 (80251227140529) false).map Grid.toRows)
private def box27020_7_gram12_left : Option (Grid 12) := box27020_7_gram12_leftRows.map Grid.ofRows
private theorem box27020_7_gram12_left_eq : splitChild? row27020Orientation.signs box27020_7_gram12_run0 0 0 3 7 (80251227140529) false = box27020_7_gram12_left := by decide +kernel

private def box27020_7_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram12_run0 0 0 3 7 (80251227140529) true).map Grid.toRows)
private def box27020_7_gram12_right : Option (Grid 12) := box27020_7_gram12_rightRows.map Grid.ofRows
private theorem box27020_7_gram12_right_eq : splitChild? row27020Orientation.signs box27020_7_gram12_run0 0 0 3 7 (80251227140529) true = box27020_7_gram12_right := by decide +kernel

private def box27020_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram12_left.bind (run row27020Orientation.signs 32 0x321032b721b7b175b174b354b453b2532150b540b394b573b453b072b35293525491b371b0519341534150413270b450b597b38792b6b17491749753b253b072b4715471537174317031))).map Grid.toRows)
private def box27020_7_gram13_run0 : Option (Grid 12) := box27020_7_gram13_run0Rows.map Grid.ofRows
private theorem box27020_7_gram13_run0_eq : (box27020_7_gram12_left.bind (run row27020Orientation.signs 32 0x321032b721b7b175b174b354b453b2532150b540b394b573b453b072b35293525491b371b0519341534150413270b450b597b38792b6b17491749753b253b072b4715471537174317031)) = box27020_7_gram13_run0 := by decide +kernel

private def box27020_7_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram13_run0.bind (run row27020Orientation.signs 5 0x321032b721b7b175b174))).map Grid.toRows)
private def box27020_7_gram13_run32 : Option (Grid 12) := box27020_7_gram13_run32Rows.map Grid.ofRows
private theorem box27020_7_gram13_run32_eq : (box27020_7_gram13_run0.bind (run row27020Orientation.signs 5 0x321032b721b7b175b174)) = box27020_7_gram13_run32 := by decide +kernel

private theorem box27020_7_gram13_run : box27020_7_gram12_left.bind (run row27020Orientation.signs 37 0x321032b721b7b175b174b354b453b2532150b540b394b573b453b072b35293525491b371b0519341534150413270b450b597b38792b6b17491749753b253b072b4715471537174317031) = box27020_7_gram13_run32 :=
  run_from_eq row27020Orientation.signs 32 5 0x321032b721b7b175b174b354b453b2532150b540b394b573b453b072b35293525491b371b0519341534150413270b450b597b38792b6b17491749753b253b072b4715471537174317031 box27020_7_gram13_run0_eq (box27020_7_gram13_run32_eq)

def box27020_7_gram13 : Tree 12 := .close 37 0x321032b721b7b175b174b354b453b2532150b540b394b573b453b072b35293525491b371b0519341534150413270b450b597b38792b6b17491749753b253b072b4715471537174317031
private theorem box27020_7_gram13_checked : box27020_7_gram13.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram12_left = true :=
  Tree.checkToFrom_close_eq box27020_7_gram13_run (by decide +kernel)

private def box27020_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram12_right.bind (run row27020Orientation.signs 32 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051934142312130321042b7b59792b69174b5739753b253b3729352b281b45021304210321096a792b6b375827381732173a753b253b072b3715371327174317031))).map Grid.toRows)
private def box27020_7_gram14_run0 : Option (Grid 12) := box27020_7_gram14_run0Rows.map Grid.ofRows
private theorem box27020_7_gram14_run0_eq : (box27020_7_gram12_right.bind (run row27020Orientation.signs 32 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051934142312130321042b7b59792b69174b5739753b253b3729352b281b45021304210321096a792b6b375827381732173a753b253b072b3715371327174317031)) = box27020_7_gram14_run0 := by decide +kernel

private def box27020_7_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram14_run0.bind (run row27020Orientation.signs 32 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051))).map Grid.toRows)
private def box27020_7_gram14_run32 : Option (Grid 12) := box27020_7_gram14_run32Rows.map Grid.ofRows
private theorem box27020_7_gram14_run32_eq : (box27020_7_gram14_run0.bind (run row27020Orientation.signs 32 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051)) = box27020_7_gram14_run32 := by decide +kernel

private def box27020_7_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram14_run32.bind (run row27020Orientation.signs 4 0xb094b453b0539043))).map Grid.toRows)
private def box27020_7_gram14_run64 : Option (Grid 12) := box27020_7_gram14_run64Rows.map Grid.ofRows
private theorem box27020_7_gram14_run64_eq : (box27020_7_gram14_run32.bind (run row27020Orientation.signs 4 0xb094b453b0539043)) = box27020_7_gram14_run64 := by decide +kernel

private theorem box27020_7_gram14_run : box27020_7_gram12_right.bind (run row27020Orientation.signs 68 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051934142312130321042b7b59792b69174b5739753b253b3729352b281b45021304210321096a792b6b375827381732173a753b253b072b3715371327174317031) = box27020_7_gram14_run64 :=
  run_from_eq row27020Orientation.signs 32 36 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051934142312130321042b7b59792b69174b5739753b253b3729352b281b45021304210321096a792b6b375827381732173a753b253b072b3715371327174317031 box27020_7_gram14_run0_eq (run_from_eq row27020Orientation.signs 32 4 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051 box27020_7_gram14_run32_eq (box27020_7_gram14_run64_eq))

def box27020_7_gram14 : Tree 12 := .close 68 0xb094b453b05390435492b3729372b07270325491b2719271903197215021324042302130321032b7b59792b696b532b5b175b3949174b5739753b453b2539253b352935254919051934142312130321042b7b59792b69174b5739753b253b3729352b281b45021304210321096a792b6b375827381732173a753b253b072b3715371327174317031
private theorem box27020_7_gram14_checked : box27020_7_gram14.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram12_right = true :=
  Tree.checkToFrom_close_eq box27020_7_gram14_run (by decide +kernel)

def box27020_7_gram12 : Tree 12 := .split 5 0xb25332102150b051b175 3 7 (80251227140529) box27020_7_gram13 box27020_7_gram14
private theorem box27020_7_gram12_checked : box27020_7_gram12.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram10_right = true :=
  Tree.checkToFrom_split_eq box27020_7_gram12_run box27020_7_gram12_left_eq box27020_7_gram12_right_eq box27020_7_gram13_checked box27020_7_gram14_checked

def box27020_7_gram10 : Tree 12 := .split 3 0xb375b5979753 1 7 (-92226674782004) box27020_7_gram11 box27020_7_gram12
private theorem box27020_7_gram10_checked : box27020_7_gram10.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram4_right = true :=
  Tree.checkToFrom_split_eq box27020_7_gram10_run box27020_7_gram10_left_eq box27020_7_gram10_right_eq box27020_7_gram11_checked box27020_7_gram12_checked

def box27020_7_gram4 : Tree 12 := .split 4 0x96a7b187a7817451 3 7 (60549685251279) box27020_7_gram5 box27020_7_gram10
private theorem box27020_7_gram4_checked : box27020_7_gram4.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram3_left = true :=
  Tree.checkToFrom_split_eq box27020_7_gram4_run box27020_7_gram4_left_eq box27020_7_gram4_right_eq box27020_7_gram5_checked box27020_7_gram10_checked

private def box27020_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram3_right.bind (run row27020Orientation.signs 32 0xb394b450b072b253b3947031b450b075b072b2537341703132107495b3947341b450215054107495b075b072502121505410b2537052745150417031b597b39454919371975193419175))).map Grid.toRows)
private def box27020_7_gram15_run0 : Option (Grid 12) := box27020_7_gram15_run0Rows.map Grid.ofRows
private theorem box27020_7_gram15_run0_eq : (box27020_7_gram3_right.bind (run row27020Orientation.signs 32 0xb394b450b072b253b3947031b450b075b072b2537341703132107495b3947341b450215054107495b075b072502121505410b2537052745150417031b597b39454919371975193419175)) = box27020_7_gram15_run0 := by decide +kernel

private def box27020_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram15_run0.bind (run row27020Orientation.signs 5 0xb394b450b072b253b394))).map Grid.toRows)
private def box27020_7_gram15_run32 : Option (Grid 12) := box27020_7_gram15_run32Rows.map Grid.ofRows
private theorem box27020_7_gram15_run32_eq : (box27020_7_gram15_run0.bind (run row27020Orientation.signs 5 0xb394b450b072b253b394)) = box27020_7_gram15_run32 := by decide +kernel

private theorem box27020_7_gram15_run : box27020_7_gram3_right.bind (run row27020Orientation.signs 37 0xb394b450b072b253b3947031b450b075b072b2537341703132107495b3947341b450215054107495b075b072502121505410b2537052745150417031b597b39454919371975193419175) = box27020_7_gram15_run32 :=
  run_from_eq row27020Orientation.signs 32 5 0xb394b450b072b253b3947031b450b075b072b2537341703132107495b3947341b450215054107495b075b072502121505410b2537052745150417031b597b39454919371975193419175 box27020_7_gram15_run0_eq (box27020_7_gram15_run32_eq)

private def box27020_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram15_run32 0 0 3 7 (63248592679977) false).map Grid.toRows)
private def box27020_7_gram15_left : Option (Grid 12) := box27020_7_gram15_leftRows.map Grid.ofRows
private theorem box27020_7_gram15_left_eq : splitChild? row27020Orientation.signs box27020_7_gram15_run32 0 0 3 7 (63248592679977) false = box27020_7_gram15_left := by decide +kernel

private def box27020_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram15_run32 0 0 3 7 (63248592679977) true).map Grid.toRows)
private def box27020_7_gram15_right : Option (Grid 12) := box27020_7_gram15_rightRows.map Grid.ofRows
private theorem box27020_7_gram15_right_eq : splitChild? row27020Orientation.signs box27020_7_gram15_run32 0 0 3 7 (63248592679977) true = box27020_7_gram15_right := by decide +kernel

private def box27020_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431))).map Grid.toRows)
private def box27020_7_gram16_run0 : Option (Grid 12) := box27020_7_gram16_run0Rows.map Grid.ofRows
private theorem box27020_7_gram16_run0_eq : (box27020_7_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431)) = box27020_7_gram16_run0 := by decide +kernel

private theorem box27020_7_gram16_run : box27020_7_gram15_left.bind (run row27020Orientation.signs 3 0x417371437431) = box27020_7_gram16_run0 :=
  box27020_7_gram16_run0_eq

def box27020_7_gram16 : Tree 12 := .close 3 0x417371437431
private theorem box27020_7_gram16_checked : box27020_7_gram16.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box27020_7_gram16_run (by decide +kernel)

private def box27020_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram15_right.bind (run row27020Orientation.signs 32 0x312032b721b732b5b394b182935282712130321021b792b682b632b5b175b394b194b2539371975193415341b4502150b597b075b3949174b372b07254919371975193415041b45096a7b0759174a753b253b072547174317031))).map Grid.toRows)
private def box27020_7_gram17_run0 : Option (Grid 12) := box27020_7_gram17_run0Rows.map Grid.ofRows
private theorem box27020_7_gram17_run0_eq : (box27020_7_gram15_right.bind (run row27020Orientation.signs 32 0x312032b721b732b5b394b182935282712130321021b792b682b632b5b175b394b194b2539371975193415341b4502150b597b075b3949174b372b07254919371975193415041b45096a7b0759174a753b253b072547174317031)) = box27020_7_gram17_run0 := by decide +kernel

private def box27020_7_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram17_run0.bind (run row27020Orientation.signs 13 0x312032b721b732b5b394b182935282712130321021b792b682b6))).map Grid.toRows)
private def box27020_7_gram17_run32 : Option (Grid 12) := box27020_7_gram17_run32Rows.map Grid.ofRows
private theorem box27020_7_gram17_run32_eq : (box27020_7_gram17_run0.bind (run row27020Orientation.signs 13 0x312032b721b732b5b394b182935282712130321021b792b682b6)) = box27020_7_gram17_run32 := by decide +kernel

private theorem box27020_7_gram17_run : box27020_7_gram15_right.bind (run row27020Orientation.signs 45 0x312032b721b732b5b394b182935282712130321021b792b682b632b5b175b394b194b2539371975193415341b4502150b597b075b3949174b372b07254919371975193415041b45096a7b0759174a753b253b072547174317031) = box27020_7_gram17_run32 :=
  run_from_eq row27020Orientation.signs 32 13 0x312032b721b732b5b394b182935282712130321021b792b682b632b5b175b394b194b2539371975193415341b4502150b597b075b3949174b372b07254919371975193415041b45096a7b0759174a753b253b072547174317031 box27020_7_gram17_run0_eq (box27020_7_gram17_run32_eq)

def box27020_7_gram17 : Tree 12 := .close 45 0x312032b721b732b5b394b182935282712130321021b792b682b632b5b175b394b194b2539371975193415341b4502150b597b075b3949174b372b07254919371975193415041b45096a7b0759174a753b253b072547174317031
private theorem box27020_7_gram17_checked : box27020_7_gram17.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27020_7_gram17_run (by decide +kernel)

def box27020_7_gram15 : Tree 12 := .split 37 0xb394b450b072b253b3947031b450b075b072b2537341703132107495b3947341b450215054107495b075b072502121505410b2537052745150417031b597b39454919371975193419175 3 7 (63248592679977) box27020_7_gram16 box27020_7_gram17
private theorem box27020_7_gram15_checked : box27020_7_gram15.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram3_right = true :=
  Tree.checkToFrom_split_eq box27020_7_gram15_run box27020_7_gram15_left_eq box27020_7_gram15_right_eq box27020_7_gram16_checked box27020_7_gram17_checked

def box27020_7_gram3 : Tree 12 := .split 1 0xb387 1 7 (-69426919148979) box27020_7_gram4 box27020_7_gram15
private theorem box27020_7_gram3_checked : box27020_7_gram3.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram2_left = true :=
  Tree.checkToFrom_split_eq box27020_7_gram3_run box27020_7_gram3_left_eq box27020_7_gram3_right_eq box27020_7_gram4_checked box27020_7_gram15_checked

private def box27020_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753))).map Grid.toRows)
private def box27020_7_gram18_run0 : Option (Grid 12) := box27020_7_gram18_run0Rows.map Grid.ofRows
private theorem box27020_7_gram18_run0_eq : (box27020_7_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753)) = box27020_7_gram18_run0 := by decide +kernel

private theorem box27020_7_gram18_run : box27020_7_gram2_right.bind (run row27020Orientation.signs 5 0xb37596a7b597a7539753) = box27020_7_gram18_run0 :=
  box27020_7_gram18_run0_eq

private def box27020_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram18_run0 0 0 1 7 (-69426919148979) false).map Grid.toRows)
private def box27020_7_gram18_left : Option (Grid 12) := box27020_7_gram18_leftRows.map Grid.ofRows
private theorem box27020_7_gram18_left_eq : splitChild? row27020Orientation.signs box27020_7_gram18_run0 0 0 1 7 (-69426919148979) false = box27020_7_gram18_left := by decide +kernel

private def box27020_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram18_run0 0 0 1 7 (-69426919148979) true).map Grid.toRows)
private def box27020_7_gram18_right : Option (Grid 12) := box27020_7_gram18_rightRows.map Grid.ofRows
private theorem box27020_7_gram18_right_eq : splitChild? row27020Orientation.signs box27020_7_gram18_run0 0 0 1 7 (-69426919148979) true = box27020_7_gram18_right := by decide +kernel

private def box27020_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram18_left.bind (run row27020Orientation.signs 32 0x7043749270329271423197217421732121303210328792b682b6b25392539143b3729352b28142317321532142302130321092b68273b253b372b281734121303210b187b175217332717451))).map Grid.toRows)
private def box27020_7_gram19_run0 : Option (Grid 12) := box27020_7_gram19_run0Rows.map Grid.ofRows
private theorem box27020_7_gram19_run0_eq : (box27020_7_gram18_left.bind (run row27020Orientation.signs 32 0x7043749270329271423197217421732121303210328792b682b6b25392539143b3729352b28142317321532142302130321092b68273b253b372b281734121303210b187b175217332717451)) = box27020_7_gram19_run0 := by decide +kernel

private def box27020_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram19_run0.bind (run row27020Orientation.signs 6 0x704374927032927142319721))).map Grid.toRows)
private def box27020_7_gram19_run32 : Option (Grid 12) := box27020_7_gram19_run32Rows.map Grid.ofRows
private theorem box27020_7_gram19_run32_eq : (box27020_7_gram19_run0.bind (run row27020Orientation.signs 6 0x704374927032927142319721)) = box27020_7_gram19_run32 := by decide +kernel

private theorem box27020_7_gram19_run : box27020_7_gram18_left.bind (run row27020Orientation.signs 38 0x7043749270329271423197217421732121303210328792b682b6b25392539143b3729352b28142317321532142302130321092b68273b253b372b281734121303210b187b175217332717451) = box27020_7_gram19_run32 :=
  run_from_eq row27020Orientation.signs 32 6 0x7043749270329271423197217421732121303210328792b682b6b25392539143b3729352b28142317321532142302130321092b68273b253b372b281734121303210b187b175217332717451 box27020_7_gram19_run0_eq (box27020_7_gram19_run32_eq)

def box27020_7_gram19 : Tree 12 := .close 38 0x7043749270329271423197217421732121303210328792b682b6b25392539143b3729352b28142317321532142302130321092b68273b253b372b281734121303210b187b175217332717451
private theorem box27020_7_gram19_checked : box27020_7_gram19.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box27020_7_gram19_run (by decide +kernel)

private def box27020_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram18_right.bind (run row27020Orientation.signs 10 0x925332102150b1755041b5975491975193419175))).map Grid.toRows)
private def box27020_7_gram20_run0 : Option (Grid 12) := box27020_7_gram20_run0Rows.map Grid.ofRows
private theorem box27020_7_gram20_run0_eq : (box27020_7_gram18_right.bind (run row27020Orientation.signs 10 0x925332102150b1755041b5975491975193419175)) = box27020_7_gram20_run0 := by decide +kernel

private theorem box27020_7_gram20_run : box27020_7_gram18_right.bind (run row27020Orientation.signs 10 0x925332102150b1755041b5975491975193419175) = box27020_7_gram20_run0 :=
  box27020_7_gram20_run0_eq

private def box27020_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram20_run0 0 0 3 7 (139355852808279) false).map Grid.toRows)
private def box27020_7_gram20_left : Option (Grid 12) := box27020_7_gram20_leftRows.map Grid.ofRows
private theorem box27020_7_gram20_left_eq : splitChild? row27020Orientation.signs box27020_7_gram20_run0 0 0 3 7 (139355852808279) false = box27020_7_gram20_left := by decide +kernel

private def box27020_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27020Orientation.signs box27020_7_gram20_run0 0 0 3 7 (139355852808279) true).map Grid.toRows)
private def box27020_7_gram20_right : Option (Grid 12) := box27020_7_gram20_rightRows.map Grid.ofRows
private theorem box27020_7_gram20_right_eq : splitChild? row27020Orientation.signs box27020_7_gram20_run0 0 0 3 7 (139355852808279) true = box27020_7_gram20_right := by decide +kernel

private def box27020_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram20_left.bind (run row27020Orientation.signs 32 0x312021b7328782b6b175b253b182b372827121303210b597328782b69753b253b3729352213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273))).map Grid.toRows)
private def box27020_7_gram21_run0 : Option (Grid 12) := box27020_7_gram21_run0Rows.map Grid.ofRows
private theorem box27020_7_gram21_run0_eq : (box27020_7_gram20_left.bind (run row27020Orientation.signs 32 0x312021b7328782b6b175b253b182b372827121303210b597328782b69753b253b3729352213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273)) = box27020_7_gram21_run0 := by decide +kernel

private def box27020_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram21_run0.bind (run row27020Orientation.signs 5 0x312021b7328782b6b175))).map Grid.toRows)
private def box27020_7_gram21_run32 : Option (Grid 12) := box27020_7_gram21_run32Rows.map Grid.ofRows
private theorem box27020_7_gram21_run32_eq : (box27020_7_gram21_run0.bind (run row27020Orientation.signs 5 0x312021b7328782b6b175)) = box27020_7_gram21_run32 := by decide +kernel

private theorem box27020_7_gram21_run : box27020_7_gram20_left.bind (run row27020Orientation.signs 37 0x312021b7328782b6b175b253b182b372827121303210b597328782b69753b253b3729352213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273) = box27020_7_gram21_run32 :=
  run_from_eq row27020Orientation.signs 32 5 0x312021b7328782b6b175b253b182b372827121303210b597328782b69753b253b3729352213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273 box27020_7_gram21_run0_eq (box27020_7_gram21_run32_eq)

def box27020_7_gram21 : Tree 12 := .close 37 0x312021b7328782b6b175b253b182b372827121303210b597328782b69753b253b3729352213032103295b375b253b3722130b59792b632959753b253b372935292b6b253b372b2818273
private theorem box27020_7_gram21_checked : box27020_7_gram21.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27020_7_gram21_run (by decide +kernel)

private def box27020_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27020_7_gram20_right.bind (run row27020Orientation.signs 9 0x9143937291729271213092b7937532759753))).map Grid.toRows)
private def box27020_7_gram22_run0 : Option (Grid 12) := box27020_7_gram22_run0Rows.map Grid.ofRows
private theorem box27020_7_gram22_run0_eq : (box27020_7_gram20_right.bind (run row27020Orientation.signs 9 0x9143937291729271213092b7937532759753)) = box27020_7_gram22_run0 := by decide +kernel

private theorem box27020_7_gram22_run : box27020_7_gram20_right.bind (run row27020Orientation.signs 9 0x9143937291729271213092b7937532759753) = box27020_7_gram22_run0 :=
  box27020_7_gram22_run0_eq

def box27020_7_gram22 : Tree 12 := .close 9 0x9143937291729271213092b7937532759753
private theorem box27020_7_gram22_checked : box27020_7_gram22.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box27020_7_gram22_run (by decide +kernel)

def box27020_7_gram20 : Tree 12 := .split 10 0x925332102150b1755041b5975491975193419175 3 7 (139355852808279) box27020_7_gram21 box27020_7_gram22
private theorem box27020_7_gram20_checked : box27020_7_gram20.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box27020_7_gram20_run box27020_7_gram20_left_eq box27020_7_gram20_right_eq box27020_7_gram21_checked box27020_7_gram22_checked

def box27020_7_gram18 : Tree 12 := .split 5 0xb37596a7b597a7539753 1 7 (-69426919148979) box27020_7_gram19 box27020_7_gram20
private theorem box27020_7_gram18_checked : box27020_7_gram18.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram2_right = true :=
  Tree.checkToFrom_split_eq box27020_7_gram18_run box27020_7_gram18_left_eq box27020_7_gram18_right_eq box27020_7_gram19_checked box27020_7_gram20_checked

def box27020_7_gram2 : Tree 12 := .split 0 0x0 3 7 (99952769029779) box27020_7_gram3 box27020_7_gram18
private theorem box27020_7_gram2_checked : box27020_7_gram2.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box27020_7_gram2_run box27020_7_gram2_left_eq box27020_7_gram2_right_eq box27020_7_gram3_checked box27020_7_gram18_checked

def box27020_7_gram0 : Tree 12 := .split 21 0xb495541032109341504150212150915454915041502121507395b195719592759154a152615254918271 1 7 (-115026430415028) box27020_7_gram1 box27020_7_gram2
private theorem box27020_7_gram0_checked : box27020_7_gram0.checkToFrom row27020Orientation.signs (fun _ => false) box27020_7_start = true :=
  Tree.checkToFrom_split_eq box27020_7_gram0_run box27020_7_gram0_left_eq box27020_7_gram0_right_eq box27020_7_gram1_checked box27020_7_gram2_checked

def box27020_7 : CoherenceTree 12 := .box box27020_7_gram0

theorem box27020_7_checked : box27020_7.withAngles row27020Pattern row27020Orientation.signs row27020Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27020Pattern) (s := row27020Orientation.signs) (cuts := row27020Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box27020_7_gram0)
    box27020_7_start_eq box27020_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
