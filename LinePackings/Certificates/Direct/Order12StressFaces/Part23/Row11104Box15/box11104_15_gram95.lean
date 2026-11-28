module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11104Box15.Bounds

/-! # Gram checks for row 11104 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11104_15_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram63_right.bind (run row11104Orientation.signs 3 0x876351636031))).map Grid.toRows)
private def box11104_15_gram95_run0 : Option (Grid 12) := box11104_15_gram95_run0Rows.map Grid.ofRows
private theorem box11104_15_gram95_run0_eq : (box11104_15_gram63_right.bind (run row11104Orientation.signs 3 0x876351636031)) = box11104_15_gram95_run0 := by decide +kernel

private theorem box11104_15_gram95_run : box11104_15_gram63_right.bind (run row11104Orientation.signs 3 0x876351636031) = box11104_15_gram95_run0 :=
  box11104_15_gram95_run0_eq

private def box11104_15_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram95_run0 0 0 3 4 (48915763228027) false).map Grid.toRows)
private def box11104_15_gram95_left : Option (Grid 12) := box11104_15_gram95_leftRows.map Grid.ofRows
private theorem box11104_15_gram95_left_eq : splitChild? row11104Orientation.signs box11104_15_gram95_run0 0 0 3 4 (48915763228027) false = box11104_15_gram95_left := by decide +kernel

private def box11104_15_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram95_run0 0 0 3 4 (48915763228027) true).map Grid.toRows)
private def box11104_15_gram95_right : Option (Grid 12) := box11104_15_gram95_rightRows.map Grid.ofRows
private theorem box11104_15_gram95_right_eq : splitChild? row11104Orientation.signs box11104_15_gram95_run0 0 0 3 4 (48915763228027) true = box11104_15_gram95_right := by decide +kernel

private def box11104_15_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram95_left.bind (run row11104Orientation.signs 5 0x32102140654390414031))).map Grid.toRows)
private def box11104_15_gram96_run0 : Option (Grid 12) := box11104_15_gram96_run0Rows.map Grid.ofRows
private theorem box11104_15_gram96_run0_eq : (box11104_15_gram95_left.bind (run row11104Orientation.signs 5 0x32102140654390414031)) = box11104_15_gram96_run0 := by decide +kernel

private theorem box11104_15_gram96_run : box11104_15_gram95_left.bind (run row11104Orientation.signs 5 0x32102140654390414031) = box11104_15_gram96_run0 :=
  box11104_15_gram96_run0_eq

private def box11104_15_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram96_run0 0 0 3 6 (100746856810242) false).map Grid.toRows)
private def box11104_15_gram96_left : Option (Grid 12) := box11104_15_gram96_leftRows.map Grid.ofRows
private theorem box11104_15_gram96_left_eq : splitChild? row11104Orientation.signs box11104_15_gram96_run0 0 0 3 6 (100746856810242) false = box11104_15_gram96_left := by decide +kernel

private def box11104_15_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram96_run0 0 0 3 6 (100746856810242) true).map Grid.toRows)
private def box11104_15_gram96_right : Option (Grid 12) := box11104_15_gram96_rightRows.map Grid.ofRows
private theorem box11104_15_gram96_right_eq : splitChild? row11104Orientation.signs box11104_15_gram96_run0 0 0 3 6 (100746856810242) true = box11104_15_gram96_right := by decide +kernel

private def box11104_15_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram96_left.bind (run row11104Orientation.signs 3 0x756272637163))).map Grid.toRows)
private def box11104_15_gram97_run0 : Option (Grid 12) := box11104_15_gram97_run0Rows.map Grid.ofRows
private theorem box11104_15_gram97_run0_eq : (box11104_15_gram96_left.bind (run row11104Orientation.signs 3 0x756272637163)) = box11104_15_gram97_run0 := by decide +kernel

private theorem box11104_15_gram97_run : box11104_15_gram96_left.bind (run row11104Orientation.signs 3 0x756272637163) = box11104_15_gram97_run0 :=
  box11104_15_gram97_run0_eq

private def box11104_15_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram97_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram97_left : Option (Grid 12) := box11104_15_gram97_leftRows.map Grid.ofRows
private theorem box11104_15_gram97_left_eq : splitChild? row11104Orientation.signs box11104_15_gram97_run0 0 0 3 4 (39396067590814) false = box11104_15_gram97_left := by decide +kernel

private def box11104_15_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram97_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram97_right : Option (Grid 12) := box11104_15_gram97_rightRows.map Grid.ofRows
private theorem box11104_15_gram97_right_eq : splitChild? row11104Orientation.signs box11104_15_gram97_run0 0 0 3 4 (39396067590814) true = box11104_15_gram97_right := by decide +kernel

private def box11104_15_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram97_left.bind (run row11104Orientation.signs 14 0x80439043756172613240a7b997649364746371635163614374314031))).map Grid.toRows)
private def box11104_15_gram98_run0 : Option (Grid 12) := box11104_15_gram98_run0Rows.map Grid.ofRows
private theorem box11104_15_gram98_run0_eq : (box11104_15_gram97_left.bind (run row11104Orientation.signs 14 0x80439043756172613240a7b997649364746371635163614374314031)) = box11104_15_gram98_run0 := by decide +kernel

private theorem box11104_15_gram98_run : box11104_15_gram97_left.bind (run row11104Orientation.signs 14 0x80439043756172613240a7b997649364746371635163614374314031) = box11104_15_gram98_run0 :=
  box11104_15_gram98_run0_eq

private def box11104_15_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram98_run0 0 0 3 6 (95684679320482) false).map Grid.toRows)
private def box11104_15_gram98_left : Option (Grid 12) := box11104_15_gram98_leftRows.map Grid.ofRows
private theorem box11104_15_gram98_left_eq : splitChild? row11104Orientation.signs box11104_15_gram98_run0 0 0 3 6 (95684679320482) false = box11104_15_gram98_left := by decide +kernel

private def box11104_15_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram98_run0 0 0 3 6 (95684679320482) true).map Grid.toRows)
private def box11104_15_gram98_right : Option (Grid 12) := box11104_15_gram98_rightRows.map Grid.ofRows
private theorem box11104_15_gram98_right_eq : splitChild? row11104Orientation.signs box11104_15_gram98_run0 0 0 3 6 (95684679320482) true = box11104_15_gram98_right := by decide +kernel

private def box11104_15_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram98_left.bind (run row11104Orientation.signs 15 0x75b887638790706386438043b593849395439043b3979764936474636043))).map Grid.toRows)
private def box11104_15_gram99_run0 : Option (Grid 12) := box11104_15_gram99_run0Rows.map Grid.ofRows
private theorem box11104_15_gram99_run0_eq : (box11104_15_gram98_left.bind (run row11104Orientation.signs 15 0x75b887638790706386438043b593849395439043b3979764936474636043)) = box11104_15_gram99_run0 := by decide +kernel

private theorem box11104_15_gram99_run : box11104_15_gram98_left.bind (run row11104Orientation.signs 15 0x75b887638790706386438043b593849395439043b3979764936474636043) = box11104_15_gram99_run0 :=
  box11104_15_gram99_run0_eq

private def box11104_15_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram99_run0 0 0 3 4 (34636219772208) false).map Grid.toRows)
private def box11104_15_gram99_left : Option (Grid 12) := box11104_15_gram99_leftRows.map Grid.ofRows
private theorem box11104_15_gram99_left_eq : splitChild? row11104Orientation.signs box11104_15_gram99_run0 0 0 3 4 (34636219772208) false = box11104_15_gram99_left := by decide +kernel

private def box11104_15_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram99_run0 0 0 3 4 (34636219772208) true).map Grid.toRows)
private def box11104_15_gram99_right : Option (Grid 12) := box11104_15_gram99_rightRows.map Grid.ofRows
private theorem box11104_15_gram99_right_eq : splitChild? row11104Orientation.signs box11104_15_gram99_run0 0 0 3 4 (34636219772208) true = box11104_15_gram99_right := by decide +kernel

private def box11104_15_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram99_left.bind (run row11104Orientation.signs 32 0x6085657375636543804350435362506260526571517032607063406350435062605254ba75b853b8b5745164b483718365738763756386438143504354ba75b853b88793b5938493954354bab398b597b497b39797649364b483756374639543654360434031))).map Grid.toRows)
private def box11104_15_gram100_run0 : Option (Grid 12) := box11104_15_gram100_run0Rows.map Grid.ofRows
private theorem box11104_15_gram100_run0_eq : (box11104_15_gram99_left.bind (run row11104Orientation.signs 32 0x6085657375636543804350435362506260526571517032607063406350435062605254ba75b853b8b5745164b483718365738763756386438143504354ba75b853b88793b5938493954354bab398b597b497b39797649364b483756374639543654360434031)) = box11104_15_gram100_run0 := by decide +kernel

private def box11104_15_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram100_run0.bind (run row11104Orientation.signs 19 0x6085657375636543804350435362506260526571517032607063406350435062605254ba75b8))).map Grid.toRows)
private def box11104_15_gram100_run32 : Option (Grid 12) := box11104_15_gram100_run32Rows.map Grid.ofRows
private theorem box11104_15_gram100_run32_eq : (box11104_15_gram100_run0.bind (run row11104Orientation.signs 19 0x6085657375636543804350435362506260526571517032607063406350435062605254ba75b8)) = box11104_15_gram100_run32 := by decide +kernel

private theorem box11104_15_gram100_run : box11104_15_gram99_left.bind (run row11104Orientation.signs 51 0x6085657375636543804350435362506260526571517032607063406350435062605254ba75b853b8b5745164b483718365738763756386438143504354ba75b853b88793b5938493954354bab398b597b497b39797649364b483756374639543654360434031) = box11104_15_gram100_run32 :=
  run_from_eq row11104Orientation.signs 32 19 0x6085657375636543804350435362506260526571517032607063406350435062605254ba75b853b8b5745164b483718365738763756386438143504354ba75b853b88793b5938493954354bab398b597b497b39797649364b483756374639543654360434031 box11104_15_gram100_run0_eq (box11104_15_gram100_run32_eq)

def box11104_15_gram100 : Tree 12 := .close 51 0x6085657375636543804350435362506260526571517032607063406350435062605254ba75b853b8b5745164b483718365738763756386438143504354ba75b853b88793b5938493954354bab398b597b497b39797649364b483756374639543654360434031
private theorem box11104_15_gram100_checked : box11104_15_gram100.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram99_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram100_run (by decide +kernel)

private def box11104_15_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram99_right.bind (run row11104Orientation.signs 32 0x21b7b176b685b2858265b1a4a164a154b483b673b5736573756372635163864382435362653284903240214054bab398b597b497b397a674976493648493b48365737563746371636143904380434031))).map Grid.toRows)
private def box11104_15_gram101_run0 : Option (Grid 12) := box11104_15_gram101_run0Rows.map Grid.ofRows
private theorem box11104_15_gram101_run0_eq : (box11104_15_gram99_right.bind (run row11104Orientation.signs 32 0x21b7b176b685b2858265b1a4a164a154b483b673b5736573756372635163864382435362653284903240214054bab398b597b497b397a674976493648493b48365737563746371636143904380434031)) = box11104_15_gram101_run0 := by decide +kernel

private def box11104_15_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram101_run0.bind (run row11104Orientation.signs 8 0x21b7b176b685b2858265b1a4a164a154))).map Grid.toRows)
private def box11104_15_gram101_run32 : Option (Grid 12) := box11104_15_gram101_run32Rows.map Grid.ofRows
private theorem box11104_15_gram101_run32_eq : (box11104_15_gram101_run0.bind (run row11104Orientation.signs 8 0x21b7b176b685b2858265b1a4a164a154)) = box11104_15_gram101_run32 := by decide +kernel

private theorem box11104_15_gram101_run : box11104_15_gram99_right.bind (run row11104Orientation.signs 40 0x21b7b176b685b2858265b1a4a164a154b483b673b5736573756372635163864382435362653284903240214054bab398b597b497b397a674976493648493b48365737563746371636143904380434031) = box11104_15_gram101_run32 :=
  run_from_eq row11104Orientation.signs 32 8 0x21b7b176b685b2858265b1a4a164a154b483b673b5736573756372635163864382435362653284903240214054bab398b597b497b397a674976493648493b48365737563746371636143904380434031 box11104_15_gram101_run0_eq (box11104_15_gram101_run32_eq)

def box11104_15_gram101 : Tree 12 := .close 40 0x21b7b176b685b2858265b1a4a164a154b483b673b5736573756372635163864382435362653284903240214054bab398b597b497b397a674976493648493b48365737563746371636143904380434031
private theorem box11104_15_gram101_checked : box11104_15_gram101.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram99_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram101_run (by decide +kernel)

def box11104_15_gram99 : Tree 12 := .split 15 0x75b887638790706386438043b593849395439043b3979764936474636043 3 4 (34636219772208) box11104_15_gram100 box11104_15_gram101
private theorem box11104_15_gram99_checked : box11104_15_gram99.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram98_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram99_run box11104_15_gram99_left_eq box11104_15_gram99_right_eq box11104_15_gram100_checked box11104_15_gram101_checked

private def box11104_15_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram98_right.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b5738763726371638643726132618790321075b8b497a397a0976194b593b4938493b483b67395439143904387902170a7b9a3b9b398b397a376a674976493648763756374637263706365436043))).map Grid.toRows)
private def box11104_15_gram102_run0 : Option (Grid 12) := box11104_15_gram102_run0Rows.map Grid.ofRows
private theorem box11104_15_gram102_run0_eq : (box11104_15_gram98_right.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b5738763726371638643726132618790321075b8b497a397a0976194b593b4938493b483b67395439143904387902170a7b9a3b9b398b397a376a674976493648763756374637263706365436043)) = box11104_15_gram102_run0 := by decide +kernel

private def box11104_15_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram102_run0.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b573876372637163864372613261))).map Grid.toRows)
private def box11104_15_gram102_run32 : Option (Grid 12) := box11104_15_gram102_run32Rows.map Grid.ofRows
private theorem box11104_15_gram102_run32_eq : (box11104_15_gram102_run0.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b573876372637163864372613261)) = box11104_15_gram102_run32 := by decide +kernel

private def box11104_15_gram102_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram102_run32.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a1546573756372637063504350626052725151702170))).map Grid.toRows)
private def box11104_15_gram102_run64 : Option (Grid 12) := box11104_15_gram102_run64Rows.map Grid.ofRows
private theorem box11104_15_gram102_run64_eq : (box11104_15_gram102_run32.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a1546573756372637063504350626052725151702170)) = box11104_15_gram102_run64 := by decide +kernel

private def box11104_15_gram102_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram102_run64.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674))).map Grid.toRows)
private def box11104_15_gram102_run96 : Option (Grid 12) := box11104_15_gram102_run96Rows.map Grid.ofRows
private theorem box11104_15_gram102_run96_eq : (box11104_15_gram102_run64.bind (run row11104Orientation.signs 32 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674)) = box11104_15_gram102_run96 := by decide +kernel

private def box11104_15_gram102_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram102_run96.bind (run row11104Orientation.signs 1 0x21b7))).map Grid.toRows)
private def box11104_15_gram102_run128 : Option (Grid 12) := box11104_15_gram102_run128Rows.map Grid.ofRows
private theorem box11104_15_gram102_run128_eq : (box11104_15_gram102_run96.bind (run row11104Orientation.signs 1 0x21b7)) = box11104_15_gram102_run128 := by decide +kernel

private theorem box11104_15_gram102_run : box11104_15_gram98_right.bind (run row11104Orientation.signs 129 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b5738763726371638643726132618790321075b8b497a397a0976194b593b4938493b483b67395439143904387902170a7b9a3b9b398b397a376a674976493648763756374637263706365436043) = box11104_15_gram102_run128 :=
  run_from_eq row11104Orientation.signs 32 97 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b5738763726371638643726132618790321075b8b497a397a0976194b593b4938493b483b67395439143904387902170a7b9a3b9b398b397a376a674976493648763756374637263706365436043 box11104_15_gram102_run0_eq (run_from_eq row11104Orientation.signs 32 65 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b573876372637163864372613261 box11104_15_gram102_run32_eq (run_from_eq row11104Orientation.signs 32 33 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a1546573756372637063504350626052725151702170 box11104_15_gram102_run64_eq (run_from_eq row11104Orientation.signs 32 1 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674 box11104_15_gram102_run96_eq (box11104_15_gram102_run128_eq))))

def box11104_15_gram102 : Tree 12 := .close 129 0x21b7b197b1a6b2a5b685a674a254a15454a36573a763756372637163a6436543a2435362b671b5717251a3415170217061303210a397b197b1a642763276b1a4a674a164a154a763726371637063a643506260527251a341517021703260b45061303210b097b0a5b6855164a154657375637263706350435062605272515170217054ba53b832655164b5736573756372637063504350626052321054ba53b83265b573657375635043217054ba75b853b88793b5738763726371638643726132618790321075b8b497a397a0976194b593b4938493b483b67395439143904387902170a7b9a3b9b398b397a376a674976493648763756374637263706365436043
private theorem box11104_15_gram102_checked : box11104_15_gram102.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram98_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram102_run (by decide +kernel)

def box11104_15_gram98 : Tree 12 := .split 14 0x80439043756172613240a7b997649364746371635163614374314031 3 6 (95684679320482) box11104_15_gram99 box11104_15_gram102
private theorem box11104_15_gram98_checked : box11104_15_gram98.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram97_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram98_run box11104_15_gram98_left_eq box11104_15_gram98_right_eq box11104_15_gram99_checked box11104_15_gram102_checked

private def box11104_15_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram97_right.bind (run row11104Orientation.signs 32 0x54bab57375b8b5738790849075b8b4979243804372618790b490b540a7b9b09761949764b5938493b483b2737563746372639143904350436532756132407430b3989364b0738463546351637063654360434031))).map Grid.toRows)
private def box11104_15_gram103_run0 : Option (Grid 12) := box11104_15_gram103_run0Rows.map Grid.ofRows
private theorem box11104_15_gram103_run0_eq : (box11104_15_gram97_right.bind (run row11104Orientation.signs 32 0x54bab57375b8b5738790849075b8b4979243804372618790b490b540a7b9b09761949764b5938493b483b2737563746372639143904350436532756132407430b3989364b0738463546351637063654360434031)) = box11104_15_gram103_run0 := by decide +kernel

private def box11104_15_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram103_run0.bind (run row11104Orientation.signs 10 0x54bab57375b8b5738790849075b8b49792438043))).map Grid.toRows)
private def box11104_15_gram103_run32 : Option (Grid 12) := box11104_15_gram103_run32Rows.map Grid.ofRows
private theorem box11104_15_gram103_run32_eq : (box11104_15_gram103_run0.bind (run row11104Orientation.signs 10 0x54bab57375b8b5738790849075b8b49792438043)) = box11104_15_gram103_run32 := by decide +kernel

private theorem box11104_15_gram103_run : box11104_15_gram97_right.bind (run row11104Orientation.signs 42 0x54bab57375b8b5738790849075b8b4979243804372618790b490b540a7b9b09761949764b5938493b483b2737563746372639143904350436532756132407430b3989364b0738463546351637063654360434031) = box11104_15_gram103_run32 :=
  run_from_eq row11104Orientation.signs 32 10 0x54bab57375b8b5738790849075b8b4979243804372618790b490b540a7b9b09761949764b5938493b483b2737563746372639143904350436532756132407430b3989364b0738463546351637063654360434031 box11104_15_gram103_run0_eq (box11104_15_gram103_run32_eq)

private def box11104_15_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram103_run32 0 0 3 6 (95684679320482) false).map Grid.toRows)
private def box11104_15_gram103_left : Option (Grid 12) := box11104_15_gram103_leftRows.map Grid.ofRows
private theorem box11104_15_gram103_left_eq : splitChild? row11104Orientation.signs box11104_15_gram103_run32 0 0 3 6 (95684679320482) false = box11104_15_gram103_left := by decide +kernel

private def box11104_15_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram103_run32 0 0 3 6 (95684679320482) true).map Grid.toRows)
private def box11104_15_gram103_right : Option (Grid 12) := box11104_15_gram103_rightRows.map Grid.ofRows
private theorem box11104_15_gram103_right_eq : splitChild? row11104Orientation.signs box11104_15_gram103_run32 0 0 3 6 (95684679320482) true = box11104_15_gram103_right := by decide +kernel

private def box11104_15_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram103_left.bind (run row11104Orientation.signs 24 0x543254b732b7b386b4765376b685b2858265b573657375638243653254ba75b853b8b497b39797648763746372638643))).map Grid.toRows)
private def box11104_15_gram104_run0 : Option (Grid 12) := box11104_15_gram104_run0Rows.map Grid.ofRows
private theorem box11104_15_gram104_run0_eq : (box11104_15_gram103_left.bind (run row11104Orientation.signs 24 0x543254b732b7b386b4765376b685b2858265b573657375638243653254ba75b853b8b497b39797648763746372638643)) = box11104_15_gram104_run0 := by decide +kernel

private theorem box11104_15_gram104_run : box11104_15_gram103_left.bind (run row11104Orientation.signs 24 0x543254b732b7b386b4765376b685b2858265b573657375638243653254ba75b853b8b497b39797648763746372638643) = box11104_15_gram104_run0 :=
  box11104_15_gram104_run0_eq

def box11104_15_gram104 : Tree 12 := .close 24 0x543254b732b7b386b4765376b685b2858265b573657375638243653254ba75b853b8b497b39797648763746372638643
private theorem box11104_15_gram104_checked : box11104_15_gram104.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram103_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram104_run (by decide +kernel)

private def box11104_15_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram103_right.bind (run row11104Orientation.signs 32 0xa25454b3b483a243a3b25472b37274525432a341324054ba75b853b8b398b497b397b297a197b2a5a274976493649264a254b483b573876375638463746372634263716386436532))).map Grid.toRows)
private def box11104_15_gram105_run0 : Option (Grid 12) := box11104_15_gram105_run0Rows.map Grid.ofRows
private theorem box11104_15_gram105_run0_eq : (box11104_15_gram103_right.bind (run row11104Orientation.signs 32 0xa25454b3b483a243a3b25472b37274525432a341324054ba75b853b8b398b497b397b297a197b2a5a274976493649264a254b483b573876375638463746372634263716386436532)) = box11104_15_gram105_run0 := by decide +kernel

private def box11104_15_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram105_run0.bind (run row11104Orientation.signs 4 0xa25454b3b483a243))).map Grid.toRows)
private def box11104_15_gram105_run32 : Option (Grid 12) := box11104_15_gram105_run32Rows.map Grid.ofRows
private theorem box11104_15_gram105_run32_eq : (box11104_15_gram105_run0.bind (run row11104Orientation.signs 4 0xa25454b3b483a243)) = box11104_15_gram105_run32 := by decide +kernel

private theorem box11104_15_gram105_run : box11104_15_gram103_right.bind (run row11104Orientation.signs 36 0xa25454b3b483a243a3b25472b37274525432a341324054ba75b853b8b398b497b397b297a197b2a5a274976493649264a254b483b573876375638463746372634263716386436532) = box11104_15_gram105_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0xa25454b3b483a243a3b25472b37274525432a341324054ba75b853b8b398b497b397b297a197b2a5a274976493649264a254b483b573876375638463746372634263716386436532 box11104_15_gram105_run0_eq (box11104_15_gram105_run32_eq)

def box11104_15_gram105 : Tree 12 := .close 36 0xa25454b3b483a243a3b25472b37274525432a341324054ba75b853b8b398b497b397b297a197b2a5a274976493649264a254b483b573876375638463746372634263716386436532
private theorem box11104_15_gram105_checked : box11104_15_gram105.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram103_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram105_run (by decide +kernel)

def box11104_15_gram103 : Tree 12 := .split 42 0x54bab57375b8b5738790849075b8b4979243804372618790b490b540a7b9b09761949764b5938493b483b2737563746372639143904350436532756132407430b3989364b0738463546351637063654360434031 3 6 (95684679320482) box11104_15_gram104 box11104_15_gram105
private theorem box11104_15_gram103_checked : box11104_15_gram103.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram97_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram103_run box11104_15_gram103_left_eq box11104_15_gram103_right_eq box11104_15_gram104_checked box11104_15_gram105_checked

def box11104_15_gram97 : Tree 12 := .split 3 0x756272637163 3 4 (39396067590814) box11104_15_gram98 box11104_15_gram103
private theorem box11104_15_gram97_checked : box11104_15_gram97.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram96_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram97_run box11104_15_gram97_left_eq box11104_15_gram97_right_eq box11104_15_gram98_checked box11104_15_gram103_checked

private def box11104_15_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram96_right.bind (run row11104Orientation.signs 16 0x75b8b57375b88753746575637561b59395437562b39893648763726351636543))).map Grid.toRows)
private def box11104_15_gram106_run0 : Option (Grid 12) := box11104_15_gram106_run0Rows.map Grid.ofRows
private theorem box11104_15_gram106_run0_eq : (box11104_15_gram96_right.bind (run row11104Orientation.signs 16 0x75b8b57375b88753746575637561b59395437562b39893648763726351636543)) = box11104_15_gram106_run0 := by decide +kernel

private theorem box11104_15_gram106_run : box11104_15_gram96_right.bind (run row11104Orientation.signs 16 0x75b8b57375b88753746575637561b59395437562b39893648763726351636543) = box11104_15_gram106_run0 :=
  box11104_15_gram106_run0_eq

private def box11104_15_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram106_run0 0 0 3 4 (39396067590814) false).map Grid.toRows)
private def box11104_15_gram106_left : Option (Grid 12) := box11104_15_gram106_leftRows.map Grid.ofRows
private theorem box11104_15_gram106_left_eq : splitChild? row11104Orientation.signs box11104_15_gram106_run0 0 0 3 4 (39396067590814) false = box11104_15_gram106_left := by decide +kernel

private def box11104_15_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram106_run0 0 0 3 4 (39396067590814) true).map Grid.toRows)
private def box11104_15_gram106_right : Option (Grid 12) := box11104_15_gram106_rightRows.map Grid.ofRows
private theorem box11104_15_gram106_right_eq : splitChild? row11104Orientation.signs box11104_15_gram106_run0 0 0 3 4 (39396067590814) true = box11104_15_gram106_right := by decide +kernel

private def box11104_15_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram106_left.bind (run row11104Orientation.signs 11 0x8753756353b88493b573b398b3979764936474634031))).map Grid.toRows)
private def box11104_15_gram107_run0 : Option (Grid 12) := box11104_15_gram107_run0Rows.map Grid.ofRows
private theorem box11104_15_gram107_run0_eq : (box11104_15_gram106_left.bind (run row11104Orientation.signs 11 0x8753756353b88493b573b398b3979764936474634031)) = box11104_15_gram107_run0 := by decide +kernel

private theorem box11104_15_gram107_run : box11104_15_gram106_left.bind (run row11104Orientation.signs 11 0x8753756353b88493b573b398b3979764936474634031) = box11104_15_gram107_run0 :=
  box11104_15_gram107_run0_eq

private def box11104_15_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram107_run0 0 0 3 6 (105809034300002) false).map Grid.toRows)
private def box11104_15_gram107_left : Option (Grid 12) := box11104_15_gram107_leftRows.map Grid.ofRows
private theorem box11104_15_gram107_left_eq : splitChild? row11104Orientation.signs box11104_15_gram107_run0 0 0 3 6 (105809034300002) false = box11104_15_gram107_left := by decide +kernel

private def box11104_15_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram107_run0 0 0 3 6 (105809034300002) true).map Grid.toRows)
private def box11104_15_gram107_right : Option (Grid 12) := box11104_15_gram107_rightRows.map Grid.ofRows
private theorem box11104_15_gram107_right_eq : splitChild? row11104Orientation.signs box11104_15_gram107_run0 0 0 3 6 (105809034300002) true = box11104_15_gram107_right := by decide +kernel

private def box11104_15_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram107_left.bind (run row11104Orientation.signs 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b48353b8b39797649364b673b5738763756374636043))).map Grid.toRows)
private def box11104_15_gram108_run0 : Option (Grid 12) := box11104_15_gram108_run0Rows.map Grid.ofRows
private theorem box11104_15_gram108_run0_eq : (box11104_15_gram107_left.bind (run row11104Orientation.signs 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b48353b8b39797649364b673b5738763756374636043)) = box11104_15_gram108_run0 := by decide +kernel

private theorem box11104_15_gram108_run : box11104_15_gram107_left.bind (run row11104Orientation.signs 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b48353b8b39797649364b673b5738763756374636043) = box11104_15_gram108_run0 :=
  box11104_15_gram108_run0_eq

def box11104_15_gram108 : Tree 12 := .close 26 0x40535043506254ba53b8b386b476b376b685b5736573864375b887938493b48353b8b39797649364b673b5738763756374636043
private theorem box11104_15_gram108_checked : box11104_15_gram108.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram107_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram108_run (by decide +kernel)

private def box11104_15_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram107_right.bind (run row11104Orientation.signs 21 0x53b853b7b386b376b685b673b5736573756375b853b8b398b39797649364b57387637563746386436543))).map Grid.toRows)
private def box11104_15_gram109_run0 : Option (Grid 12) := box11104_15_gram109_run0Rows.map Grid.ofRows
private theorem box11104_15_gram109_run0_eq : (box11104_15_gram107_right.bind (run row11104Orientation.signs 21 0x53b853b7b386b376b685b673b5736573756375b853b8b398b39797649364b57387637563746386436543)) = box11104_15_gram109_run0 := by decide +kernel

private theorem box11104_15_gram109_run : box11104_15_gram107_right.bind (run row11104Orientation.signs 21 0x53b853b7b386b376b685b673b5736573756375b853b8b398b39797649364b57387637563746386436543) = box11104_15_gram109_run0 :=
  box11104_15_gram109_run0_eq

def box11104_15_gram109 : Tree 12 := .close 21 0x53b853b7b386b376b685b673b5736573756375b853b8b398b39797649364b57387637563746386436543
private theorem box11104_15_gram109_checked : box11104_15_gram109.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram107_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram109_run (by decide +kernel)

def box11104_15_gram107 : Tree 12 := .split 11 0x8753756353b88493b573b398b3979764936474634031 3 6 (105809034300002) box11104_15_gram108 box11104_15_gram109
private theorem box11104_15_gram107_checked : box11104_15_gram107.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram106_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram107_run box11104_15_gram107_left_eq box11104_15_gram107_right_eq box11104_15_gram108_checked box11104_15_gram109_checked

private def box11104_15_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram106_right.bind (run row11104Orientation.signs 21 0x53b7b386b376b685b673b573756386536532324053b8b398b397976493643264b5737563746365434031))).map Grid.toRows)
private def box11104_15_gram110_run0 : Option (Grid 12) := box11104_15_gram110_run0Rows.map Grid.ofRows
private theorem box11104_15_gram110_run0_eq : (box11104_15_gram106_right.bind (run row11104Orientation.signs 21 0x53b7b386b376b685b673b573756386536532324053b8b398b397976493643264b5737563746365434031)) = box11104_15_gram110_run0 := by decide +kernel

private theorem box11104_15_gram110_run : box11104_15_gram106_right.bind (run row11104Orientation.signs 21 0x53b7b386b376b685b673b573756386536532324053b8b398b397976493643264b5737563746365434031) = box11104_15_gram110_run0 :=
  box11104_15_gram110_run0_eq

def box11104_15_gram110 : Tree 12 := .close 21 0x53b7b386b376b685b673b573756386536532324053b8b398b397976493643264b5737563746365434031
private theorem box11104_15_gram110_checked : box11104_15_gram110.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram106_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram110_run (by decide +kernel)

def box11104_15_gram106 : Tree 12 := .split 16 0x75b8b57375b88753746575637561b59395437562b39893648763726351636543 3 4 (39396067590814) box11104_15_gram107 box11104_15_gram110
private theorem box11104_15_gram106_checked : box11104_15_gram106.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram96_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram106_run box11104_15_gram106_left_eq box11104_15_gram106_right_eq box11104_15_gram107_checked box11104_15_gram110_checked

def box11104_15_gram96 : Tree 12 := .split 5 0x32102140654390414031 3 6 (100746856810242) box11104_15_gram97 box11104_15_gram106
private theorem box11104_15_gram96_checked : box11104_15_gram96.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram95_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram96_run box11104_15_gram96_left_eq box11104_15_gram96_right_eq box11104_15_gram97_checked box11104_15_gram106_checked

private def box11104_15_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram95_right.bind (run row11104Orientation.signs 32 0x8043849075b88753b5403240b097756390626532743275217520b0989264b07372634263216370639243904380435043603290413240b39893643264b48384635463845365434031))).map Grid.toRows)
private def box11104_15_gram111_run0 : Option (Grid 12) := box11104_15_gram111_run0Rows.map Grid.ofRows
private theorem box11104_15_gram111_run0_eq : (box11104_15_gram95_right.bind (run row11104Orientation.signs 32 0x8043849075b88753b5403240b097756390626532743275217520b0989264b07372634263216370639243904380435043603290413240b39893643264b48384635463845365434031)) = box11104_15_gram111_run0 := by decide +kernel

private def box11104_15_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram111_run0.bind (run row11104Orientation.signs 4 0x8043849075b88753))).map Grid.toRows)
private def box11104_15_gram111_run32 : Option (Grid 12) := box11104_15_gram111_run32Rows.map Grid.ofRows
private theorem box11104_15_gram111_run32_eq : (box11104_15_gram111_run0.bind (run row11104Orientation.signs 4 0x8043849075b88753)) = box11104_15_gram111_run32 := by decide +kernel

private theorem box11104_15_gram111_run : box11104_15_gram95_right.bind (run row11104Orientation.signs 36 0x8043849075b88753b5403240b097756390626532743275217520b0989264b07372634263216370639243904380435043603290413240b39893643264b48384635463845365434031) = box11104_15_gram111_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0x8043849075b88753b5403240b097756390626532743275217520b0989264b07372634263216370639243904380435043603290413240b39893643264b48384635463845365434031 box11104_15_gram111_run0_eq (box11104_15_gram111_run32_eq)

private def box11104_15_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram111_run32 0 0 3 6 (100746856810242) false).map Grid.toRows)
private def box11104_15_gram111_left : Option (Grid 12) := box11104_15_gram111_leftRows.map Grid.ofRows
private theorem box11104_15_gram111_left_eq : splitChild? row11104Orientation.signs box11104_15_gram111_run32 0 0 3 6 (100746856810242) false = box11104_15_gram111_left := by decide +kernel

private def box11104_15_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram111_run32 0 0 3 6 (100746856810242) true).map Grid.toRows)
private def box11104_15_gram111_right : Option (Grid 12) := box11104_15_gram111_rightRows.map Grid.ofRows
private theorem box11104_15_gram111_right_eq : splitChild? row11104Orientation.signs box11104_15_gram111_run32 0 0 3 6 (100746856810242) true = box11104_15_gram111_right := by decide +kernel

private def box11104_15_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram111_left.bind (run row11104Orientation.signs 32 0xb386b685b285b5738643824380438490804384908043849075b8b097b5738753804390626532603184903240b297976493649264b273876375637463426361436043906265326031))).map Grid.toRows)
private def box11104_15_gram112_run0 : Option (Grid 12) := box11104_15_gram112_run0Rows.map Grid.ofRows
private theorem box11104_15_gram112_run0_eq : (box11104_15_gram111_left.bind (run row11104Orientation.signs 32 0xb386b685b285b5738643824380438490804384908043849075b8b097b5738753804390626532603184903240b297976493649264b273876375637463426361436043906265326031)) = box11104_15_gram112_run0 := by decide +kernel

private def box11104_15_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram112_run0.bind (run row11104Orientation.signs 4 0xb386b685b285b573))).map Grid.toRows)
private def box11104_15_gram112_run32 : Option (Grid 12) := box11104_15_gram112_run32Rows.map Grid.ofRows
private theorem box11104_15_gram112_run32_eq : (box11104_15_gram112_run0.bind (run row11104Orientation.signs 4 0xb386b685b285b573)) = box11104_15_gram112_run32 := by decide +kernel

private theorem box11104_15_gram112_run : box11104_15_gram111_left.bind (run row11104Orientation.signs 36 0xb386b685b285b5738643824380438490804384908043849075b8b097b5738753804390626532603184903240b297976493649264b273876375637463426361436043906265326031) = box11104_15_gram112_run32 :=
  run_from_eq row11104Orientation.signs 32 4 0xb386b685b285b5738643824380438490804384908043849075b8b097b5738753804390626532603184903240b297976493649264b273876375637463426361436043906265326031 box11104_15_gram112_run0_eq (box11104_15_gram112_run32_eq)

private def box11104_15_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram112_run32 0 0 3 4 (58435458865239) false).map Grid.toRows)
private def box11104_15_gram112_left : Option (Grid 12) := box11104_15_gram112_leftRows.map Grid.ofRows
private theorem box11104_15_gram112_left_eq : splitChild? row11104Orientation.signs box11104_15_gram112_run32 0 0 3 4 (58435458865239) false = box11104_15_gram112_left := by decide +kernel

private def box11104_15_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11104Orientation.signs box11104_15_gram112_run32 0 0 3 4 (58435458865239) true).map Grid.toRows)
private def box11104_15_gram112_right : Option (Grid 12) := box11104_15_gram112_rightRows.map Grid.ofRows
private theorem box11104_15_gram112_right_eq : splitChild? row11104Orientation.signs box11104_15_gram112_run32 0 0 3 4 (58435458865239) true = box11104_15_gram112_right := by decide +kernel

private def box11104_15_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram112_left.bind (run row11104Orientation.signs 32 0xa25454b3a2b342b354a3b2a3b483b2737263a253a243a3b2b3725432a341324053b8b398b397b297a197b285a2749764936492643264a254b573756374637263426371638243914361436532403184903240))).map Grid.toRows)
private def box11104_15_gram113_run0 : Option (Grid 12) := box11104_15_gram113_run0Rows.map Grid.ofRows
private theorem box11104_15_gram113_run0_eq : (box11104_15_gram112_left.bind (run row11104Orientation.signs 32 0xa25454b3a2b342b354a3b2a3b483b2737263a253a243a3b2b3725432a341324053b8b398b397b297a197b285a2749764936492643264a254b573756374637263426371638243914361436532403184903240)) = box11104_15_gram113_run0 := by decide +kernel

private def box11104_15_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram113_run0.bind (run row11104Orientation.signs 9 0xa25454b3a2b342b354a3b2a3b483b2737263))).map Grid.toRows)
private def box11104_15_gram113_run32 : Option (Grid 12) := box11104_15_gram113_run32Rows.map Grid.ofRows
private theorem box11104_15_gram113_run32_eq : (box11104_15_gram113_run0.bind (run row11104Orientation.signs 9 0xa25454b3a2b342b354a3b2a3b483b2737263)) = box11104_15_gram113_run32 := by decide +kernel

private theorem box11104_15_gram113_run : box11104_15_gram112_left.bind (run row11104Orientation.signs 41 0xa25454b3a2b342b354a3b2a3b483b2737263a253a243a3b2b3725432a341324053b8b398b397b297a197b285a2749764936492643264a254b573756374637263426371638243914361436532403184903240) = box11104_15_gram113_run32 :=
  run_from_eq row11104Orientation.signs 32 9 0xa25454b3a2b342b354a3b2a3b483b2737263a253a243a3b2b3725432a341324053b8b398b397b297a197b285a2749764936492643264a254b573756374637263426371638243914361436532403184903240 box11104_15_gram113_run0_eq (box11104_15_gram113_run32_eq)

def box11104_15_gram113 : Tree 12 := .close 41 0xa25454b3a2b342b354a3b2a3b483b2737263a253a243a3b2b3725432a341324053b8b398b397b297a197b285a2749764936492643264a254b573756374637263426371638243914361436532403184903240
private theorem box11104_15_gram113_checked : box11104_15_gram113.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram112_left = true :=
  Tree.checkToFrom_close_eq box11104_15_gram113_run (by decide +kernel)

private def box11104_15_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram112_right.bind (run row11104Orientation.signs 32 0x7253724374b2b47253727532b4803240b420432072b975b853b8b397b097b28597649364926432648763846374637263426370638643824390438043b0424031b49084903240))).map Grid.toRows)
private def box11104_15_gram114_run0 : Option (Grid 12) := box11104_15_gram114_run0Rows.map Grid.ofRows
private theorem box11104_15_gram114_run0_eq : (box11104_15_gram112_right.bind (run row11104Orientation.signs 32 0x7253724374b2b47253727532b4803240b420432072b975b853b8b397b097b28597649364926432648763846374637263426370638643824390438043b0424031b49084903240)) = box11104_15_gram114_run0 := by decide +kernel

private def box11104_15_gram114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram114_run0.bind (run row11104Orientation.signs 3 0x7253724374b2))).map Grid.toRows)
private def box11104_15_gram114_run32 : Option (Grid 12) := box11104_15_gram114_run32Rows.map Grid.ofRows
private theorem box11104_15_gram114_run32_eq : (box11104_15_gram114_run0.bind (run row11104Orientation.signs 3 0x7253724374b2)) = box11104_15_gram114_run32 := by decide +kernel

private theorem box11104_15_gram114_run : box11104_15_gram112_right.bind (run row11104Orientation.signs 35 0x7253724374b2b47253727532b4803240b420432072b975b853b8b397b097b28597649364926432648763846374637263426370638643824390438043b0424031b49084903240) = box11104_15_gram114_run32 :=
  run_from_eq row11104Orientation.signs 32 3 0x7253724374b2b47253727532b4803240b420432072b975b853b8b397b097b28597649364926432648763846374637263426370638643824390438043b0424031b49084903240 box11104_15_gram114_run0_eq (box11104_15_gram114_run32_eq)

def box11104_15_gram114 : Tree 12 := .close 35 0x7253724374b2b47253727532b4803240b420432072b975b853b8b397b097b28597649364926432648763846374637263426370638643824390438043b0424031b49084903240
private theorem box11104_15_gram114_checked : box11104_15_gram114.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram112_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram114_run (by decide +kernel)

def box11104_15_gram112 : Tree 12 := .split 36 0xb386b685b285b5738643824380438490804384908043849075b8b097b5738753804390626532603184903240b297976493649264b273876375637463426361436043906265326031 3 4 (58435458865239) box11104_15_gram113 box11104_15_gram114
private theorem box11104_15_gram112_checked : box11104_15_gram112.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram111_left = true :=
  Tree.checkToFrom_split_eq box11104_15_gram112_run box11104_15_gram112_left_eq box11104_15_gram112_right_eq box11104_15_gram113_checked box11104_15_gram114_checked

private def box11104_15_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11104_15_gram111_right.bind (run row11104Orientation.signs 31 0x21b7b285b183b5737563726382432143436265327132823184903240213075b8b39893643264b57387638463726342638163814380439062603260318490))).map Grid.toRows)
private def box11104_15_gram115_run0 : Option (Grid 12) := box11104_15_gram115_run0Rows.map Grid.ofRows
private theorem box11104_15_gram115_run0_eq : (box11104_15_gram111_right.bind (run row11104Orientation.signs 31 0x21b7b285b183b5737563726382432143436265327132823184903240213075b8b39893643264b57387638463726342638163814380439062603260318490)) = box11104_15_gram115_run0 := by decide +kernel

private theorem box11104_15_gram115_run : box11104_15_gram111_right.bind (run row11104Orientation.signs 31 0x21b7b285b183b5737563726382432143436265327132823184903240213075b8b39893643264b57387638463726342638163814380439062603260318490) = box11104_15_gram115_run0 :=
  box11104_15_gram115_run0_eq

def box11104_15_gram115 : Tree 12 := .close 31 0x21b7b285b183b5737563726382432143436265327132823184903240213075b8b39893643264b57387638463726342638163814380439062603260318490
private theorem box11104_15_gram115_checked : box11104_15_gram115.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram111_right = true :=
  Tree.checkToFrom_close_eq box11104_15_gram115_run (by decide +kernel)

def box11104_15_gram111 : Tree 12 := .split 36 0x8043849075b88753b5403240b097756390626532743275217520b0989264b07372634263216370639243904380435043603290413240b39893643264b48384635463845365434031 3 6 (100746856810242) box11104_15_gram112 box11104_15_gram115
private theorem box11104_15_gram111_checked : box11104_15_gram111.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram95_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram111_run box11104_15_gram111_left_eq box11104_15_gram111_right_eq box11104_15_gram112_checked box11104_15_gram115_checked

def box11104_15_gram95 : Tree 12 := .split 3 0x876351636031 3 4 (48915763228027) box11104_15_gram96 box11104_15_gram111
theorem box11104_15_gram95_checked : box11104_15_gram95.checkToFrom row11104Orientation.signs (fun _ => false) box11104_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box11104_15_gram95_run box11104_15_gram95_left_eq box11104_15_gram95_right_eq box11104_15_gram96_checked box11104_15_gram111_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
