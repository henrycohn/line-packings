module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box01.Bounds

/-! # Gram checks for row 18909 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_1_gram2_run0 : Option (Grid 12) := box18909_1_gram2_run0Rows.map Grid.ofRows
private theorem box18909_1_gram2_run0_eq : (box18909_1_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_1_gram2_run0 := by decide +kernel

private theorem box18909_1_gram2_run : box18909_1_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_1_gram2_run0 :=
  box18909_1_gram2_run0_eq

private def box18909_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram2_run0 0 0 5 9 (1332881810427) false).map Grid.toRows)
private def box18909_1_gram2_left : Option (Grid 12) := box18909_1_gram2_leftRows.map Grid.ofRows
private theorem box18909_1_gram2_left_eq : splitChild? row18909Orientation.signs box18909_1_gram2_run0 0 0 5 9 (1332881810427) false = box18909_1_gram2_left := by decide +kernel

private def box18909_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram2_run0 0 0 5 9 (1332881810427) true).map Grid.toRows)
private def box18909_1_gram2_right : Option (Grid 12) := box18909_1_gram2_rightRows.map Grid.ofRows
private theorem box18909_1_gram2_right_eq : splitChild? row18909Orientation.signs box18909_1_gram2_run0 0 0 5 9 (1332881810427) true = box18909_1_gram2_right := by decide +kernel

private def box18909_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram2_left.bind (run row18909Orientation.signs 18 0x539150312130321061949153215360922130321021535391905192539153539191539351))).map Grid.toRows)
private def box18909_1_gram3_run0 : Option (Grid 12) := box18909_1_gram3_run0Rows.map Grid.ofRows
private theorem box18909_1_gram3_run0_eq : (box18909_1_gram2_left.bind (run row18909Orientation.signs 18 0x539150312130321061949153215360922130321021535391905192539153539191539351)) = box18909_1_gram3_run0 := by decide +kernel

private theorem box18909_1_gram3_run : box18909_1_gram2_left.bind (run row18909Orientation.signs 18 0x539150312130321061949153215360922130321021535391905192539153539191539351) = box18909_1_gram3_run0 :=
  box18909_1_gram3_run0_eq

private def box18909_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram3_run0 0 0 5 9 (-22244114417185) false).map Grid.toRows)
private def box18909_1_gram3_left : Option (Grid 12) := box18909_1_gram3_leftRows.map Grid.ofRows
private theorem box18909_1_gram3_left_eq : splitChild? row18909Orientation.signs box18909_1_gram3_run0 0 0 5 9 (-22244114417185) false = box18909_1_gram3_left := by decide +kernel

private def box18909_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram3_run0 0 0 5 9 (-22244114417185) true).map Grid.toRows)
private def box18909_1_gram3_right : Option (Grid 12) := box18909_1_gram3_rightRows.map Grid.ofRows
private theorem box18909_1_gram3_right_eq : splitChild? row18909Orientation.signs box18909_1_gram3_run0 0 0 5 9 (-22244114417185) true = box18909_1_gram3_right := by decide +kernel

private def box18909_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram3_left.bind (run row18909Orientation.signs 17 0x76917621213061207296329661947293719360939253725391539053539193516320))).map Grid.toRows)
private def box18909_1_gram4_run0 : Option (Grid 12) := box18909_1_gram4_run0Rows.map Grid.ofRows
private theorem box18909_1_gram4_run0_eq : (box18909_1_gram3_left.bind (run row18909Orientation.signs 17 0x76917621213061207296329661947293719360939253725391539053539193516320)) = box18909_1_gram4_run0 := by decide +kernel

private theorem box18909_1_gram4_run : box18909_1_gram3_left.bind (run row18909Orientation.signs 17 0x76917621213061207296329661947293719360939253725391539053539193516320) = box18909_1_gram4_run0 :=
  box18909_1_gram4_run0_eq

def box18909_1_gram4 : Tree 12 := .close 17 0x76917621213061207296329661947293719360939253725391539053539193516320
private theorem box18909_1_gram4_checked : box18909_1_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram4_run (by decide +kernel)

private def box18909_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram3_right.bind (run row18909Orientation.signs 8 0x61206092213032109253215321303210))).map Grid.toRows)
private def box18909_1_gram5_run0 : Option (Grid 12) := box18909_1_gram5_run0Rows.map Grid.ofRows
private theorem box18909_1_gram5_run0_eq : (box18909_1_gram3_right.bind (run row18909Orientation.signs 8 0x61206092213032109253215321303210)) = box18909_1_gram5_run0 := by decide +kernel

private theorem box18909_1_gram5_run : box18909_1_gram3_right.bind (run row18909Orientation.signs 8 0x61206092213032109253215321303210) = box18909_1_gram5_run0 :=
  box18909_1_gram5_run0_eq

private def box18909_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram5_run0 0 0 1 9 (36250253112566) false).map Grid.toRows)
private def box18909_1_gram5_left : Option (Grid 12) := box18909_1_gram5_leftRows.map Grid.ofRows
private theorem box18909_1_gram5_left_eq : splitChild? row18909Orientation.signs box18909_1_gram5_run0 0 0 1 9 (36250253112566) false = box18909_1_gram5_left := by decide +kernel

private def box18909_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram5_run0 0 0 1 9 (36250253112566) true).map Grid.toRows)
private def box18909_1_gram5_right : Option (Grid 12) := box18909_1_gram5_rightRows.map Grid.ofRows
private theorem box18909_1_gram5_right_eq : splitChild? row18909Orientation.signs box18909_1_gram5_run0 0 0 1 9 (36250253112566) true = box18909_1_gram5_right := by decide +kernel

private def box18909_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram5_left.bind (run row18909Orientation.signs 21 0x709676959063706376536372536260526532769165915031639061207296619460527591659153919051))).map Grid.toRows)
private def box18909_1_gram6_run0 : Option (Grid 12) := box18909_1_gram6_run0Rows.map Grid.ofRows
private theorem box18909_1_gram6_run0_eq : (box18909_1_gram5_left.bind (run row18909Orientation.signs 21 0x709676959063706376536372536260526532769165915031639061207296619460527591659153919051)) = box18909_1_gram6_run0 := by decide +kernel

private theorem box18909_1_gram6_run : box18909_1_gram5_left.bind (run row18909Orientation.signs 21 0x709676959063706376536372536260526532769165915031639061207296619460527591659153919051) = box18909_1_gram6_run0 :=
  box18909_1_gram6_run0_eq

def box18909_1_gram6 : Tree 12 := .close 21 0x709676959063706376536372536260526532769165915031639061207296619460527591659153919051
private theorem box18909_1_gram6_checked : box18909_1_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram6_run (by decide +kernel)

private def box18909_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram5_right.bind (run row18909Orientation.signs 5 0x31203296215353919351))).map Grid.toRows)
private def box18909_1_gram7_run0 : Option (Grid 12) := box18909_1_gram7_run0Rows.map Grid.ofRows
private theorem box18909_1_gram7_run0_eq : (box18909_1_gram5_right.bind (run row18909Orientation.signs 5 0x31203296215353919351)) = box18909_1_gram7_run0 := by decide +kernel

private theorem box18909_1_gram7_run : box18909_1_gram5_right.bind (run row18909Orientation.signs 5 0x31203296215353919351) = box18909_1_gram7_run0 :=
  box18909_1_gram7_run0_eq

def box18909_1_gram7 : Tree 12 := .close 5 0x31203296215353919351
private theorem box18909_1_gram7_checked : box18909_1_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram5_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram7_run (by decide +kernel)

def box18909_1_gram5 : Tree 12 := .split 8 0x61206092213032109253215321303210 1 9 (36250253112566) box18909_1_gram6 box18909_1_gram7
private theorem box18909_1_gram5_checked : box18909_1_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram5_run box18909_1_gram5_left_eq box18909_1_gram5_right_eq box18909_1_gram6_checked box18909_1_gram7_checked

def box18909_1_gram3 : Tree 12 := .split 18 0x539150312130321061949153215360922130321021535391905192539153539191539351 5 9 (-22244114417185) box18909_1_gram4 box18909_1_gram5
private theorem box18909_1_gram3_checked : box18909_1_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram3_run box18909_1_gram3_left_eq box18909_1_gram3_right_eq box18909_1_gram4_checked box18909_1_gram5_checked

private def box18909_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram2_right.bind (run row18909Orientation.signs 1 0x9153))).map Grid.toRows)
private def box18909_1_gram8_run0 : Option (Grid 12) := box18909_1_gram8_run0Rows.map Grid.ofRows
private theorem box18909_1_gram8_run0_eq : (box18909_1_gram2_right.bind (run row18909Orientation.signs 1 0x9153)) = box18909_1_gram8_run0 := by decide +kernel

private theorem box18909_1_gram8_run : box18909_1_gram2_right.bind (run row18909Orientation.signs 1 0x9153) = box18909_1_gram8_run0 :=
  box18909_1_gram8_run0_eq

private def box18909_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram8_run0 0 0 1 9 (59307869094382) false).map Grid.toRows)
private def box18909_1_gram8_left : Option (Grid 12) := box18909_1_gram8_leftRows.map Grid.ofRows
private theorem box18909_1_gram8_left_eq : splitChild? row18909Orientation.signs box18909_1_gram8_run0 0 0 1 9 (59307869094382) false = box18909_1_gram8_left := by decide +kernel

private def box18909_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram8_run0 0 0 1 9 (59307869094382) true).map Grid.toRows)
private def box18909_1_gram8_right : Option (Grid 12) := box18909_1_gram8_rightRows.map Grid.ofRows
private theorem box18909_1_gram8_right_eq : splitChild? row18909Orientation.signs box18909_1_gram8_run0 0 0 1 9 (59307869094382) true = box18909_1_gram8_right := by decide +kernel

private def box18909_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram8_left.bind (run row18909Orientation.signs 2 0x61944391))).map Grid.toRows)
private def box18909_1_gram9_run0 : Option (Grid 12) := box18909_1_gram9_run0Rows.map Grid.ofRows
private theorem box18909_1_gram9_run0_eq : (box18909_1_gram8_left.bind (run row18909Orientation.signs 2 0x61944391)) = box18909_1_gram9_run0 := by decide +kernel

private theorem box18909_1_gram9_run : box18909_1_gram8_left.bind (run row18909Orientation.signs 2 0x61944391) = box18909_1_gram9_run0 :=
  box18909_1_gram9_run0_eq

private def box18909_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram9_run0 0 0 3 9 (-136357994590269) false).map Grid.toRows)
private def box18909_1_gram9_left : Option (Grid 12) := box18909_1_gram9_leftRows.map Grid.ofRows
private theorem box18909_1_gram9_left_eq : splitChild? row18909Orientation.signs box18909_1_gram9_run0 0 0 3 9 (-136357994590269) false = box18909_1_gram9_left := by decide +kernel

private def box18909_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram9_run0 0 0 3 9 (-136357994590269) true).map Grid.toRows)
private def box18909_1_gram9_right : Option (Grid 12) := box18909_1_gram9_rightRows.map Grid.ofRows
private theorem box18909_1_gram9_right_eq : splitChild? row18909Orientation.signs box18909_1_gram9_run0 0 0 3 9 (-136357994590269) true = box18909_1_gram9_right := by decide +kernel

private def box18909_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram9_left.bind (run row18909Orientation.signs 32 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a971903121303210a1957593a971503121303210a397a1955391a9719351a19521535391a971a195a9719351a195a971213032106397a175759321537591539190519531))).map Grid.toRows)
private def box18909_1_gram10_run0 : Option (Grid 12) := box18909_1_gram10_run0Rows.map Grid.ofRows
private theorem box18909_1_gram10_run0_eq : (box18909_1_gram9_left.bind (run row18909Orientation.signs 32 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a971903121303210a1957593a971503121303210a397a1955391a9719351a19521535391a971a195a9719351a195a971213032106397a175759321537591539190519531)) = box18909_1_gram10_run0 := by decide +kernel

private def box18909_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram10_run0.bind (run row18909Orientation.signs 32 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a9719031))).map Grid.toRows)
private def box18909_1_gram10_run32 : Option (Grid 12) := box18909_1_gram10_run32Rows.map Grid.ofRows
private theorem box18909_1_gram10_run32_eq : (box18909_1_gram10_run0.bind (run row18909Orientation.signs 32 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a9719031)) = box18909_1_gram10_run32 := by decide +kernel

private def box18909_1_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram10_run32.bind (run row18909Orientation.signs 12 0xa395a195726363727691a9716170a19560527691a9716520))).map Grid.toRows)
private def box18909_1_gram10_run64 : Option (Grid 12) := box18909_1_gram10_run64Rows.map Grid.ofRows
private theorem box18909_1_gram10_run64_eq : (box18909_1_gram10_run32.bind (run row18909Orientation.signs 12 0xa395a195726363727691a9716170a19560527691a9716520)) = box18909_1_gram10_run64 := by decide +kernel

private theorem box18909_1_gram10_run : box18909_1_gram9_left.bind (run row18909Orientation.signs 76 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a971903121303210a1957593a971503121303210a397a1955391a9719351a19521535391a971a195a9719351a195a971213032106397a175759321537591539190519531) = box18909_1_gram10_run64 :=
  run_from_eq row18909Orientation.signs 32 44 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a971903121303210a1957593a971503121303210a397a1955391a9719351a19521535391a971a195a9719351a195a971213032106397a175759321537591539190519531 box18909_1_gram10_run0_eq (run_from_eq row18909Orientation.signs 32 12 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a9719031 box18909_1_gram10_run32_eq (box18909_1_gram10_run64_eq))

private def box18909_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram10_run64 0 0 1 9 (36994301662011) false).map Grid.toRows)
private def box18909_1_gram10_left : Option (Grid 12) := box18909_1_gram10_leftRows.map Grid.ofRows
private theorem box18909_1_gram10_left_eq : splitChild? row18909Orientation.signs box18909_1_gram10_run64 0 0 1 9 (36994301662011) false = box18909_1_gram10_left := by decide +kernel

private def box18909_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram10_run64 0 0 1 9 (36994301662011) true).map Grid.toRows)
private def box18909_1_gram10_right : Option (Grid 12) := box18909_1_gram10_rightRows.map Grid.ofRows
private theorem box18909_1_gram10_right_eq : splitChild? row18909Orientation.signs box18909_1_gram10_run64 0 0 1 9 (36994301662011) true = box18909_1_gram10_right := by decide +kernel

private def box18909_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram10_left.bind (run row18909Orientation.signs 26 0x72a5756372636372653275a172a17691a291a971213032102196927692a5a1956194a27372636372617272a17691a291a9716170))).map Grid.toRows)
private def box18909_1_gram11_run0 : Option (Grid 12) := box18909_1_gram11_run0Rows.map Grid.ofRows
private theorem box18909_1_gram11_run0_eq : (box18909_1_gram10_left.bind (run row18909Orientation.signs 26 0x72a5756372636372653275a172a17691a291a971213032102196927692a5a1956194a27372636372617272a17691a291a9716170)) = box18909_1_gram11_run0 := by decide +kernel

private theorem box18909_1_gram11_run : box18909_1_gram10_left.bind (run row18909Orientation.signs 26 0x72a5756372636372653275a172a17691a291a971213032102196927692a5a1956194a27372636372617272a17691a291a9716170) = box18909_1_gram11_run0 :=
  box18909_1_gram11_run0_eq

def box18909_1_gram11 : Tree 12 := .close 26 0x72a5756372636372653275a172a17691a291a971213032102196927692a5a1956194a27372636372617272a17691a291a9716170
private theorem box18909_1_gram11_checked : box18909_1_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram11_run (by decide +kernel)

private def box18909_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram10_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_1_gram12_run0 : Option (Grid 12) := box18909_1_gram12_run0Rows.map Grid.ofRows
private theorem box18909_1_gram12_run0_eq : (box18909_1_gram10_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_1_gram12_run0 := by decide +kernel

private theorem box18909_1_gram12_run : box18909_1_gram10_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_1_gram12_run0 :=
  box18909_1_gram12_run0_eq

def box18909_1_gram12 : Tree 12 := .close 1 0x9531
private theorem box18909_1_gram12_checked : box18909_1_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram12_run (by decide +kernel)

def box18909_1_gram10 : Tree 12 := .split 76 0xa395a195726363727691a9716170a19560527691a97165206120a19572536052603276a1a691a9716520612032107296a1959253215360526032a971213065203210a195215360526032a97121303210a1957093a971903121303210a1957593a971503121303210a397a1955391a9719351a19521535391a971a195a9719351a195a971213032106397a175759321537591539190519531 1 9 (36994301662011) box18909_1_gram11 box18909_1_gram12
private theorem box18909_1_gram10_checked : box18909_1_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram10_run box18909_1_gram10_left_eq box18909_1_gram10_right_eq box18909_1_gram11_checked box18909_1_gram12_checked

private def box18909_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram9_right.bind (run row18909Orientation.signs 1 0x8193))).map Grid.toRows)
private def box18909_1_gram13_run0 : Option (Grid 12) := box18909_1_gram13_run0Rows.map Grid.ofRows
private theorem box18909_1_gram13_run0_eq : (box18909_1_gram9_right.bind (run row18909Orientation.signs 1 0x8193)) = box18909_1_gram13_run0 := by decide +kernel

private theorem box18909_1_gram13_run : box18909_1_gram9_right.bind (run row18909Orientation.signs 1 0x8193) = box18909_1_gram13_run0 :=
  box18909_1_gram13_run0_eq

private def box18909_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram13_run0 0 0 5 9 (24909878038039) false).map Grid.toRows)
private def box18909_1_gram13_left : Option (Grid 12) := box18909_1_gram13_leftRows.map Grid.ofRows
private theorem box18909_1_gram13_left_eq : splitChild? row18909Orientation.signs box18909_1_gram13_run0 0 0 5 9 (24909878038039) false = box18909_1_gram13_left := by decide +kernel

private def box18909_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram13_run0 0 0 5 9 (24909878038039) true).map Grid.toRows)
private def box18909_1_gram13_right : Option (Grid 12) := box18909_1_gram13_rightRows.map Grid.ofRows
private theorem box18909_1_gram13_right_eq : splitChild? row18909Orientation.signs box18909_1_gram13_run0 0 0 5 9 (24909878038039) true = box18909_1_gram13_right := by decide +kernel

private def box18909_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram13_left.bind (run row18909Orientation.signs 27 0xa195a97121303210a1952153a971a195a971a19598538591a971a1959853a971a1956052a97185415031a195a9757593759154915391))).map Grid.toRows)
private def box18909_1_gram14_run0 : Option (Grid 12) := box18909_1_gram14_run0Rows.map Grid.ofRows
private theorem box18909_1_gram14_run0_eq : (box18909_1_gram13_left.bind (run row18909Orientation.signs 27 0xa195a97121303210a1952153a971a195a971a19598538591a971a1959853a971a1956052a97185415031a195a9757593759154915391)) = box18909_1_gram14_run0 := by decide +kernel

private theorem box18909_1_gram14_run : box18909_1_gram13_left.bind (run row18909Orientation.signs 27 0xa195a97121303210a1952153a971a195a971a19598538591a971a1959853a971a1956052a97185415031a195a9757593759154915391) = box18909_1_gram14_run0 :=
  box18909_1_gram14_run0_eq

private def box18909_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram14_run0 0 0 1 9 (36994301662011) false).map Grid.toRows)
private def box18909_1_gram14_left : Option (Grid 12) := box18909_1_gram14_leftRows.map Grid.ofRows
private theorem box18909_1_gram14_left_eq : splitChild? row18909Orientation.signs box18909_1_gram14_run0 0 0 1 9 (36994301662011) false = box18909_1_gram14_left := by decide +kernel

private def box18909_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_1_gram14_run0 0 0 1 9 (36994301662011) true).map Grid.toRows)
private def box18909_1_gram14_right : Option (Grid 12) := box18909_1_gram14_rightRows.map Grid.ofRows
private theorem box18909_1_gram14_right_eq : splitChild? row18909Orientation.signs box18909_1_gram14_run0 0 0 1 9 (36994301662011) true = box18909_1_gram14_right := by decide +kernel

private def box18909_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram14_left.bind (run row18909Orientation.signs 32 0x86535362635265326591321086ba85a9a6b8a8b62196a69586956395619585949853925361526532a8918591a971639021303210a19561949853215381438591549153914391a9719051))).map Grid.toRows)
private def box18909_1_gram15_run0 : Option (Grid 12) := box18909_1_gram15_run0Rows.map Grid.ofRows
private theorem box18909_1_gram15_run0_eq : (box18909_1_gram14_left.bind (run row18909Orientation.signs 32 0x86535362635265326591321086ba85a9a6b8a8b62196a69586956395619585949853925361526532a8918591a971639021303210a19561949853215381438591549153914391a9719051)) = box18909_1_gram15_run0 := by decide +kernel

private def box18909_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram15_run0.bind (run row18909Orientation.signs 5 0x86535362635265326591))).map Grid.toRows)
private def box18909_1_gram15_run32 : Option (Grid 12) := box18909_1_gram15_run32Rows.map Grid.ofRows
private theorem box18909_1_gram15_run32_eq : (box18909_1_gram15_run0.bind (run row18909Orientation.signs 5 0x86535362635265326591)) = box18909_1_gram15_run32 := by decide +kernel

private theorem box18909_1_gram15_run : box18909_1_gram14_left.bind (run row18909Orientation.signs 37 0x86535362635265326591321086ba85a9a6b8a8b62196a69586956395619585949853925361526532a8918591a971639021303210a19561949853215381438591549153914391a9719051) = box18909_1_gram15_run32 :=
  run_from_eq row18909Orientation.signs 32 5 0x86535362635265326591321086ba85a9a6b8a8b62196a69586956395619585949853925361526532a8918591a971639021303210a19561949853215381438591549153914391a9719051 box18909_1_gram15_run0_eq (box18909_1_gram15_run32_eq)

def box18909_1_gram15 : Tree 12 := .close 37 0x86535362635265326591321086ba85a9a6b8a8b62196a69586956395619585949853925361526532a8918591a971639021303210a19561949853215381438591549153914391a9719051
private theorem box18909_1_gram15_checked : box18909_1_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_1_gram15_run (by decide +kernel)

private def box18909_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram14_right.bind (run row18909Orientation.signs 7 0x6594645365326390549153919051))).map Grid.toRows)
private def box18909_1_gram16_run0 : Option (Grid 12) := box18909_1_gram16_run0Rows.map Grid.ofRows
private theorem box18909_1_gram16_run0_eq : (box18909_1_gram14_right.bind (run row18909Orientation.signs 7 0x6594645365326390549153919051)) = box18909_1_gram16_run0 := by decide +kernel

private theorem box18909_1_gram16_run : box18909_1_gram14_right.bind (run row18909Orientation.signs 7 0x6594645365326390549153919051) = box18909_1_gram16_run0 :=
  box18909_1_gram16_run0_eq

def box18909_1_gram16 : Tree 12 := .close 7 0x6594645365326390549153919051
private theorem box18909_1_gram16_checked : box18909_1_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram16_run (by decide +kernel)

def box18909_1_gram14 : Tree 12 := .split 27 0xa195a97121303210a1952153a971a195a971a19598538591a971a1959853a971a1956052a97185415031a195a9757593759154915391 1 9 (36994301662011) box18909_1_gram15 box18909_1_gram16
private theorem box18909_1_gram14_checked : box18909_1_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram13_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram14_run box18909_1_gram14_left_eq box18909_1_gram14_right_eq box18909_1_gram15_checked box18909_1_gram16_checked

private def box18909_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram13_right.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a89586959865859498536532a691a971854132102196a19561848143a971432154964296927686956495a19585947263985376918591a9718631643154966395a19561957693985364536532a9716395a19561526532a97185416390a1757593925354919051))).map Grid.toRows)
private def box18909_1_gram17_run0 : Option (Grid 12) := box18909_1_gram17_run0Rows.map Grid.ofRows
private theorem box18909_1_gram17_run0_eq : (box18909_1_gram13_right.bind (run row18909Orientation.signs 32 0x86baa6b8a8b6a89586959865859498536532a691a971854132102196a19561848143a971432154964296927686956495a19585947263985376918591a9718631643154966395a19561957693985364536532a9716395a19561526532a97185416390a1757593925354919051)) = box18909_1_gram17_run0 := by decide +kernel

private def box18909_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram17_run0.bind (run row18909Orientation.signs 22 0x86baa6b8a8b6a89586959865859498536532a691a971854132102196a19561848143a9714321549642969276))).map Grid.toRows)
private def box18909_1_gram17_run32 : Option (Grid 12) := box18909_1_gram17_run32Rows.map Grid.ofRows
private theorem box18909_1_gram17_run32_eq : (box18909_1_gram17_run0.bind (run row18909Orientation.signs 22 0x86baa6b8a8b6a89586959865859498536532a691a971854132102196a19561848143a9714321549642969276)) = box18909_1_gram17_run32 := by decide +kernel

private theorem box18909_1_gram17_run : box18909_1_gram13_right.bind (run row18909Orientation.signs 54 0x86baa6b8a8b6a89586959865859498536532a691a971854132102196a19561848143a971432154964296927686956495a19585947263985376918591a9718631643154966395a19561957693985364536532a9716395a19561526532a97185416390a1757593925354919051) = box18909_1_gram17_run32 :=
  run_from_eq row18909Orientation.signs 32 22 0x86baa6b8a8b6a89586959865859498536532a691a971854132102196a19561848143a971432154964296927686956495a19585947263985376918591a9718631643154966395a19561957693985364536532a9716395a19561526532a97185416390a1757593925354919051 box18909_1_gram17_run0_eq (box18909_1_gram17_run32_eq)

def box18909_1_gram17 : Tree 12 := .close 54 0x86baa6b8a8b6a89586959865859498536532a691a971854132102196a19561848143a971432154964296927686956495a19585947263985376918591a9718631643154966395a19561957693985364536532a9716395a19561526532a97185416390a1757593925354919051
private theorem box18909_1_gram17_checked : box18909_1_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram17_run (by decide +kernel)

def box18909_1_gram13 : Tree 12 := .split 1 0x8193 5 9 (24909878038039) box18909_1_gram14 box18909_1_gram17
private theorem box18909_1_gram13_checked : box18909_1_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram13_run box18909_1_gram13_left_eq box18909_1_gram13_right_eq box18909_1_gram14_checked box18909_1_gram17_checked

def box18909_1_gram9 : Tree 12 := .split 2 0x61944391 3 9 (-136357994590269) box18909_1_gram10 box18909_1_gram13
private theorem box18909_1_gram9_checked : box18909_1_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram9_run box18909_1_gram9_left_eq box18909_1_gram9_right_eq box18909_1_gram10_checked box18909_1_gram13_checked

private def box18909_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_1_gram8_right.bind (run row18909Orientation.signs 17 0x96545463645363926532549153914391935163909253915390535391935190519531))).map Grid.toRows)
private def box18909_1_gram18_run0 : Option (Grid 12) := box18909_1_gram18_run0Rows.map Grid.ofRows
private theorem box18909_1_gram18_run0_eq : (box18909_1_gram8_right.bind (run row18909Orientation.signs 17 0x96545463645363926532549153914391935163909253915390535391935190519531)) = box18909_1_gram18_run0 := by decide +kernel

private theorem box18909_1_gram18_run : box18909_1_gram8_right.bind (run row18909Orientation.signs 17 0x96545463645363926532549153914391935163909253915390535391935190519531) = box18909_1_gram18_run0 :=
  box18909_1_gram18_run0_eq

def box18909_1_gram18 : Tree 12 := .close 17 0x96545463645363926532549153914391935163909253915390535391935190519531
private theorem box18909_1_gram18_checked : box18909_1_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box18909_1_gram18_run (by decide +kernel)

def box18909_1_gram8 : Tree 12 := .split 1 0x9153 1 9 (59307869094382) box18909_1_gram9 box18909_1_gram18
private theorem box18909_1_gram8_checked : box18909_1_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box18909_1_gram8_run box18909_1_gram8_left_eq box18909_1_gram8_right_eq box18909_1_gram9_checked box18909_1_gram18_checked

def box18909_1_gram2 : Tree 12 := .split 2 0x63979531 5 9 (1332881810427) box18909_1_gram3 box18909_1_gram8
theorem box18909_1_gram2_checked : box18909_1_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_1_gram2_run box18909_1_gram2_left_eq box18909_1_gram2_right_eq box18909_1_gram3_checked box18909_1_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
