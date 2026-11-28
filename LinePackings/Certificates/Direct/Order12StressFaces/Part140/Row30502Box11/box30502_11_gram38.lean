module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30502Box11.Bounds

/-! # Gram checks for row 30502 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30502_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram0_right.bind (run row30502Orientation.signs 2 0xb9869832))).map Grid.toRows)
private def box30502_11_gram38_run0 : Option (Grid 12) := box30502_11_gram38_run0Rows.map Grid.ofRows
private theorem box30502_11_gram38_run0_eq : (box30502_11_gram0_right.bind (run row30502Orientation.signs 2 0xb9869832)) = box30502_11_gram38_run0 := by decide +kernel

private theorem box30502_11_gram38_run : box30502_11_gram0_right.bind (run row30502Orientation.signs 2 0xb9869832) = box30502_11_gram38_run0 :=
  box30502_11_gram38_run0_eq

private def box30502_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram38_run0 0 0 0 5 (131280148111517) false).map Grid.toRows)
private def box30502_11_gram38_left : Option (Grid 12) := box30502_11_gram38_leftRows.map Grid.ofRows
private theorem box30502_11_gram38_left_eq : splitChild? row30502Orientation.signs box30502_11_gram38_run0 0 0 0 5 (131280148111517) false = box30502_11_gram38_left := by decide +kernel

private def box30502_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram38_run0 0 0 0 5 (131280148111517) true).map Grid.toRows)
private def box30502_11_gram38_right : Option (Grid 12) := box30502_11_gram38_rightRows.map Grid.ofRows
private theorem box30502_11_gram38_right_eq : splitChild? row30502Orientation.signs box30502_11_gram38_run0 0 0 0 5 (131280148111517) true = box30502_11_gram38_right := by decide +kernel

private def box30502_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram38_left.bind (run row30502Orientation.signs 18 0x658085605086806580939052605250869075706576926052852050868592923090757065))).map Grid.toRows)
private def box30502_11_gram39_run0 : Option (Grid 12) := box30502_11_gram39_run0Rows.map Grid.ofRows
private theorem box30502_11_gram39_run0_eq : (box30502_11_gram38_left.bind (run row30502Orientation.signs 18 0x658085605086806580939052605250869075706576926052852050868592923090757065)) = box30502_11_gram39_run0 := by decide +kernel

private theorem box30502_11_gram39_run : box30502_11_gram38_left.bind (run row30502Orientation.signs 18 0x658085605086806580939052605250869075706576926052852050868592923090757065) = box30502_11_gram39_run0 :=
  box30502_11_gram39_run0_eq

def box30502_11_gram39 : Tree 12 := .close 18 0x658085605086806580939052605250869075706576926052852050868592923090757065
private theorem box30502_11_gram39_checked : box30502_11_gram39.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram38_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram39_run (by decide +kernel)

private def box30502_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram38_right.bind (run row30502Orientation.signs 1 0x2160))).map Grid.toRows)
private def box30502_11_gram40_run0 : Option (Grid 12) := box30502_11_gram40_run0Rows.map Grid.ofRows
private theorem box30502_11_gram40_run0_eq : (box30502_11_gram38_right.bind (run row30502Orientation.signs 1 0x2160)) = box30502_11_gram40_run0 := by decide +kernel

private theorem box30502_11_gram40_run : box30502_11_gram38_right.bind (run row30502Orientation.signs 1 0x2160) = box30502_11_gram40_run0 :=
  box30502_11_gram40_run0_eq

private def box30502_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram40_run0 0 0 2 3 (157688169436294) false).map Grid.toRows)
private def box30502_11_gram40_left : Option (Grid 12) := box30502_11_gram40_leftRows.map Grid.ofRows
private theorem box30502_11_gram40_left_eq : splitChild? row30502Orientation.signs box30502_11_gram40_run0 0 0 2 3 (157688169436294) false = box30502_11_gram40_left := by decide +kernel

private def box30502_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram40_run0 0 0 2 3 (157688169436294) true).map Grid.toRows)
private def box30502_11_gram40_right : Option (Grid 12) := box30502_11_gram40_rightRows.map Grid.ofRows
private theorem box30502_11_gram40_right_eq : splitChild? row30502Orientation.signs box30502_11_gram40_run0 0 0 2 3 (157688169436294) true = box30502_11_gram40_right := by decide +kernel

private def box30502_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram40_left.bind (run row30502Orientation.signs 2 0x81303120))).map Grid.toRows)
private def box30502_11_gram41_run0 : Option (Grid 12) := box30502_11_gram41_run0Rows.map Grid.ofRows
private theorem box30502_11_gram41_run0_eq : (box30502_11_gram40_left.bind (run row30502Orientation.signs 2 0x81303120)) = box30502_11_gram41_run0 := by decide +kernel

private theorem box30502_11_gram41_run : box30502_11_gram40_left.bind (run row30502Orientation.signs 2 0x81303120) = box30502_11_gram41_run0 :=
  box30502_11_gram41_run0_eq

private def box30502_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram41_run0 0 0 0 5 (169750631066612) false).map Grid.toRows)
private def box30502_11_gram41_left : Option (Grid 12) := box30502_11_gram41_leftRows.map Grid.ofRows
private theorem box30502_11_gram41_left_eq : splitChild? row30502Orientation.signs box30502_11_gram41_run0 0 0 0 5 (169750631066612) false = box30502_11_gram41_left := by decide +kernel

private def box30502_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram41_run0 0 0 0 5 (169750631066612) true).map Grid.toRows)
private def box30502_11_gram41_right : Option (Grid 12) := box30502_11_gram41_rightRows.map Grid.ofRows
private theorem box30502_11_gram41_right_eq : splitChild? row30502Orientation.signs box30502_11_gram41_run0 0 0 0 5 (169750631066612) true = box30502_11_gram41_right := by decide +kernel

private def box30502_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram41_left.bind (run row30502Orientation.signs 32 0x932032b932b892b6908390b280b2b392b982b682b06182b0b680b280618092b68093908398b280b2b9829052b932b051b680b280b160b32092b681b58093b082b932b05182b0b6808560b160b320b051b160b982b082b051b0869086b165b06580939086b6858093986390528560632090868593925360525320))).map Grid.toRows)
private def box30502_11_gram42_run0 : Option (Grid 12) := box30502_11_gram42_run0Rows.map Grid.ofRows
private theorem box30502_11_gram42_run0_eq : (box30502_11_gram41_left.bind (run row30502Orientation.signs 32 0x932032b932b892b6908390b280b2b392b982b682b06182b0b680b280618092b68093908398b280b2b9829052b932b051b680b280b160b32092b681b58093b082b932b05182b0b6808560b160b320b051b160b982b082b051b0869086b165b06580939086b6858093986390528560632090868593925360525320)) = box30502_11_gram42_run0 := by decide +kernel

private def box30502_11_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram42_run0.bind (run row30502Orientation.signs 29 0x932032b932b892b6908390b280b2b392b982b682b06182b0b680b280618092b68093908398b280b2b9829052b932b051b680b280b160b32092b6))).map Grid.toRows)
private def box30502_11_gram42_run32 : Option (Grid 12) := box30502_11_gram42_run32Rows.map Grid.ofRows
private theorem box30502_11_gram42_run32_eq : (box30502_11_gram42_run0.bind (run row30502Orientation.signs 29 0x932032b932b892b6908390b280b2b392b982b682b06182b0b680b280618092b68093908398b280b2b9829052b932b051b680b280b160b32092b6)) = box30502_11_gram42_run32 := by decide +kernel

private theorem box30502_11_gram42_run : box30502_11_gram41_left.bind (run row30502Orientation.signs 61 0x932032b932b892b6908390b280b2b392b982b682b06182b0b680b280618092b68093908398b280b2b9829052b932b051b680b280b160b32092b681b58093b082b932b05182b0b6808560b160b320b051b160b982b082b051b0869086b165b06580939086b6858093986390528560632090868593925360525320) = box30502_11_gram42_run32 :=
  run_from_eq row30502Orientation.signs 32 29 0x932032b932b892b6908390b280b2b392b982b682b06182b0b680b280618092b68093908398b280b2b9829052b932b051b680b280b160b32092b681b58093b082b932b05182b0b6808560b160b320b051b160b982b082b051b0869086b165b06580939086b6858093986390528560632090868593925360525320 box30502_11_gram42_run0_eq (box30502_11_gram42_run32_eq)

def box30502_11_gram42 : Tree 12 := .close 61 0x932032b932b892b6908390b280b2b392b982b682b06182b0b680b280618092b68093908398b280b2b9829052b932b051b680b280b160b32092b681b58093b082b932b05182b0b6808560b160b320b051b160b982b082b051b0869086b165b06580939086b6858093986390528560632090868593925360525320
private theorem box30502_11_gram42_checked : box30502_11_gram42.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram41_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram42_run (by decide +kernel)

private def box30502_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram41_right.bind (run row30502Orientation.signs 8 0xb082b051b18281602160812060522150))).map Grid.toRows)
private def box30502_11_gram43_run0 : Option (Grid 12) := box30502_11_gram43_run0Rows.map Grid.ofRows
private theorem box30502_11_gram43_run0_eq : (box30502_11_gram41_right.bind (run row30502Orientation.signs 8 0xb082b051b18281602160812060522150)) = box30502_11_gram43_run0 := by decide +kernel

private theorem box30502_11_gram43_run : box30502_11_gram41_right.bind (run row30502Orientation.signs 8 0xb082b051b18281602160812060522150) = box30502_11_gram43_run0 :=
  box30502_11_gram43_run0_eq

private def box30502_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram43_run0 0 0 2 3 (135656136264428) false).map Grid.toRows)
private def box30502_11_gram43_left : Option (Grid 12) := box30502_11_gram43_leftRows.map Grid.ofRows
private theorem box30502_11_gram43_left_eq : splitChild? row30502Orientation.signs box30502_11_gram43_run0 0 0 2 3 (135656136264428) false = box30502_11_gram43_left := by decide +kernel

private def box30502_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram43_run0 0 0 2 3 (135656136264428) true).map Grid.toRows)
private def box30502_11_gram43_right : Option (Grid 12) := box30502_11_gram43_rightRows.map Grid.ofRows
private theorem box30502_11_gram43_right_eq : splitChild? row30502Orientation.signs box30502_11_gram43_run0 0 0 2 3 (135656136264428) true = box30502_11_gram43_right := by decide +kernel

private def box30502_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram43_left.bind (run row30502Orientation.signs 1 0x7032))).map Grid.toRows)
private def box30502_11_gram44_run0 : Option (Grid 12) := box30502_11_gram44_run0Rows.map Grid.ofRows
private theorem box30502_11_gram44_run0_eq : (box30502_11_gram43_left.bind (run row30502Orientation.signs 1 0x7032)) = box30502_11_gram44_run0 := by decide +kernel

private theorem box30502_11_gram44_run : box30502_11_gram43_left.bind (run row30502Orientation.signs 1 0x7032) = box30502_11_gram44_run0 :=
  box30502_11_gram44_run0_eq

private def box30502_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram44_run0 0 0 0 5 (188985872544159) false).map Grid.toRows)
private def box30502_11_gram44_left : Option (Grid 12) := box30502_11_gram44_leftRows.map Grid.ofRows
private theorem box30502_11_gram44_left_eq : splitChild? row30502Orientation.signs box30502_11_gram44_run0 0 0 0 5 (188985872544159) false = box30502_11_gram44_left := by decide +kernel

private def box30502_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram44_run0 0 0 0 5 (188985872544159) true).map Grid.toRows)
private def box30502_11_gram44_right : Option (Grid 12) := box30502_11_gram44_rightRows.map Grid.ofRows
private theorem box30502_11_gram44_right_eq : splitChild? row30502Orientation.signs box30502_11_gram44_run0 0 0 0 5 (188985872544159) true = box30502_11_gram44_right := by decide +kernel

private def box30502_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram44_left.bind (run row30502Orientation.signs 32 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082b0515431b621b680b1604310b265b082b051b621b680312080939863b182907261529052b0514051816021606150632054979753925381b2b182605221505320))).map Grid.toRows)
private def box30502_11_gram45_run0 : Option (Grid 12) := box30502_11_gram45_run0Rows.map Grid.ofRows
private theorem box30502_11_gram45_run0_eq : (box30502_11_gram44_left.bind (run row30502Orientation.signs 32 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082b0515431b621b680b1604310b265b082b051b621b680312080939863b182907261529052b0514051816021606150632054979753925381b2b182605221505320)) = box30502_11_gram45_run0 := by decide +kernel

private def box30502_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram45_run0.bind (run row30502Orientation.signs 32 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082))).map Grid.toRows)
private def box30502_11_gram45_run32 : Option (Grid 12) := box30502_11_gram45_run32Rows.map Grid.ofRows
private theorem box30502_11_gram45_run32_eq : (box30502_11_gram45_run0.bind (run row30502Orientation.signs 32 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082)) = box30502_11_gram45_run32 := by decide +kernel

private def box30502_11_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram45_run32.bind (run row30502Orientation.signs 31 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395))).map Grid.toRows)
private def box30502_11_gram45_run64 : Option (Grid 12) := box30502_11_gram45_run64Rows.map Grid.ofRows
private theorem box30502_11_gram45_run64_eq : (box30502_11_gram45_run32.bind (run row30502Orientation.signs 31 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395)) = box30502_11_gram45_run64 := by decide +kernel

private theorem box30502_11_gram45_run : box30502_11_gram44_left.bind (run row30502Orientation.signs 95 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082b0515431b621b680b1604310b265b082b051b621b680312080939863b182907261529052b0514051816021606150632054979753925381b2b182605221505320) = box30502_11_gram45_run64 :=
  run_from_eq row30502Orientation.signs 32 63 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082b0515431b621b680b1604310b265b082b051b621b680312080939863b182907261529052b0514051816021606150632054979753925381b2b182605221505320 box30502_11_gram45_run0_eq (run_from_eq row30502Orientation.signs 32 31 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082 box30502_11_gram45_run32_eq (box30502_11_gram45_run64_eq))

private def box30502_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram45_run64 0 0 2 3 (124640119678495) false).map Grid.toRows)
private def box30502_11_gram45_left : Option (Grid 12) := box30502_11_gram45_leftRows.map Grid.ofRows
private theorem box30502_11_gram45_left_eq : splitChild? row30502Orientation.signs box30502_11_gram45_run64 0 0 2 3 (124640119678495) false = box30502_11_gram45_left := by decide +kernel

private def box30502_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram45_run64 0 0 2 3 (124640119678495) true).map Grid.toRows)
private def box30502_11_gram45_right : Option (Grid 12) := box30502_11_gram45_rightRows.map Grid.ofRows
private theorem box30502_11_gram45_right_eq : splitChild? row30502Orientation.signs box30502_11_gram45_run64 0 0 2 3 (124640119678495) true = box30502_11_gram45_right := by decide +kernel

private def box30502_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram45_left.bind (run row30502Orientation.signs 32 0xb298b9a792b6b795b295a95498b2b982b971543182b0b680a5b9b7a9b9a7a59743757194a974917480937453b98290727160762074ba9186b795b4954395b29590759753925381b2b982b9327532703254318160b32053203120))).map Grid.toRows)
private def box30502_11_gram46_run0 : Option (Grid 12) := box30502_11_gram46_run0Rows.map Grid.ofRows
private theorem box30502_11_gram46_run0_eq : (box30502_11_gram45_left.bind (run row30502Orientation.signs 32 0xb298b9a792b6b795b295a95498b2b982b971543182b0b680a5b9b7a9b9a7a59743757194a974917480937453b98290727160762074ba9186b795b4954395b29590759753925381b2b982b9327532703254318160b32053203120)) = box30502_11_gram46_run0 := by decide +kernel

private def box30502_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram46_run0.bind (run row30502Orientation.signs 13 0xb298b9a792b6b795b295a95498b2b982b971543182b0b680a5b9))).map Grid.toRows)
private def box30502_11_gram46_run32 : Option (Grid 12) := box30502_11_gram46_run32Rows.map Grid.ofRows
private theorem box30502_11_gram46_run32_eq : (box30502_11_gram46_run0.bind (run row30502Orientation.signs 13 0xb298b9a792b6b795b295a95498b2b982b971543182b0b680a5b9)) = box30502_11_gram46_run32 := by decide +kernel

private theorem box30502_11_gram46_run : box30502_11_gram45_left.bind (run row30502Orientation.signs 45 0xb298b9a792b6b795b295a95498b2b982b971543182b0b680a5b9b7a9b9a7a59743757194a974917480937453b98290727160762074ba9186b795b4954395b29590759753925381b2b982b9327532703254318160b32053203120) = box30502_11_gram46_run32 :=
  run_from_eq row30502Orientation.signs 32 13 0xb298b9a792b6b795b295a95498b2b982b971543182b0b680a5b9b7a9b9a7a59743757194a974917480937453b98290727160762074ba9186b795b4954395b29590759753925381b2b982b9327532703254318160b32053203120 box30502_11_gram46_run0_eq (box30502_11_gram46_run32_eq)

def box30502_11_gram46 : Tree 12 := .close 45 0xb298b9a792b6b795b295a95498b2b982b971543182b0b680a5b9b7a9b9a7a59743757194a974917480937453b98290727160762074ba9186b795b4954395b29590759753925381b2b982b9327532703254318160b32053203120
private theorem box30502_11_gram46_checked : box30502_11_gram46.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram46_run (by decide +kernel)

private def box30502_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram45_right.bind (run row30502Orientation.signs 32 0x2194917492544273745343725431712074ba9186b795b495749543954295975392534253615381b2b982b932983275325431b16081604230b320632053203120))).map Grid.toRows)
private def box30502_11_gram47_run0 : Option (Grid 12) := box30502_11_gram47_run0Rows.map Grid.ofRows
private theorem box30502_11_gram47_run0_eq : (box30502_11_gram45_right.bind (run row30502Orientation.signs 32 0x2194917492544273745343725431712074ba9186b795b495749543954295975392534253615381b2b982b932983275325431b16081604230b320632053203120)) = box30502_11_gram47_run0 := by decide +kernel

private theorem box30502_11_gram47_run : box30502_11_gram45_right.bind (run row30502Orientation.signs 32 0x2194917492544273745343725431712074ba9186b795b495749543954295975392534253615381b2b982b932983275325431b16081604230b320632053203120) = box30502_11_gram47_run0 :=
  box30502_11_gram47_run0_eq

def box30502_11_gram47 : Tree 12 := .close 32 0x2194917492544273745343725431712074ba9186b795b495749543954295975392534253615381b2b982b932983275325431b16081604230b320632053203120
private theorem box30502_11_gram47_checked : box30502_11_gram47.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram47_run (by decide +kernel)

def box30502_11_gram45 : Tree 12 := .split 95 0x4395b265b051b621b680b1608093b082b0515431b621b680b16090864395b26580939863b082b0515431b680b16063b8908680939863b32063b890864395b2659863b0515431b621b680b160b320b051b680b16063b84395b265b082b0515431b621b680b160b3204395b265b082b0515431b621b680b1604395b265b082b0515431b621b680b1604310b265b082b051b621b680312080939863b182907261529052b0514051816021606150632054979753925381b2b182605221505320 2 3 (124640119678495) box30502_11_gram46 box30502_11_gram47
private theorem box30502_11_gram45_checked : box30502_11_gram45.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram45_run box30502_11_gram45_left_eq box30502_11_gram45_right_eq box30502_11_gram46_checked box30502_11_gram47_checked

private def box30502_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram44_right.bind (run row30502Orientation.signs 10 0xb680b051b182405181602160549781b260522150))).map Grid.toRows)
private def box30502_11_gram48_run0 : Option (Grid 12) := box30502_11_gram48_run0Rows.map Grid.ofRows
private theorem box30502_11_gram48_run0_eq : (box30502_11_gram44_right.bind (run row30502Orientation.signs 10 0xb680b051b182405181602160549781b260522150)) = box30502_11_gram48_run0 := by decide +kernel

private theorem box30502_11_gram48_run : box30502_11_gram44_right.bind (run row30502Orientation.signs 10 0xb680b051b182405181602160549781b260522150) = box30502_11_gram48_run0 :=
  box30502_11_gram48_run0_eq

private def box30502_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram48_run0 0 0 2 3 (124640119678495) false).map Grid.toRows)
private def box30502_11_gram48_left : Option (Grid 12) := box30502_11_gram48_leftRows.map Grid.ofRows
private theorem box30502_11_gram48_left_eq : splitChild? row30502Orientation.signs box30502_11_gram48_run0 0 0 2 3 (124640119678495) false = box30502_11_gram48_left := by decide +kernel

private def box30502_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram48_run0 0 0 2 3 (124640119678495) true).map Grid.toRows)
private def box30502_11_gram48_right : Option (Grid 12) := box30502_11_gram48_rightRows.map Grid.ofRows
private theorem box30502_11_gram48_right_eq : splitChild? row30502Orientation.signs box30502_11_gram48_run0 0 0 2 3 (124640119678495) true = box30502_11_gram48_right := by decide +kernel

private def box30502_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram48_left.bind (run row30502Orientation.signs 4 0x5497975370325320))).map Grid.toRows)
private def box30502_11_gram49_run0 : Option (Grid 12) := box30502_11_gram49_run0Rows.map Grid.ofRows
private theorem box30502_11_gram49_run0_eq : (box30502_11_gram48_left.bind (run row30502Orientation.signs 4 0x5497975370325320)) = box30502_11_gram49_run0 := by decide +kernel

private theorem box30502_11_gram49_run : box30502_11_gram48_left.bind (run row30502Orientation.signs 4 0x5497975370325320) = box30502_11_gram49_run0 :=
  box30502_11_gram49_run0_eq

private def box30502_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram49_run0 0 0 0 5 (198603493282933) false).map Grid.toRows)
private def box30502_11_gram49_left : Option (Grid 12) := box30502_11_gram49_leftRows.map Grid.ofRows
private theorem box30502_11_gram49_left_eq : splitChild? row30502Orientation.signs box30502_11_gram49_run0 0 0 0 5 (198603493282933) false = box30502_11_gram49_left := by decide +kernel

private def box30502_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram49_run0 0 0 0 5 (198603493282933) true).map Grid.toRows)
private def box30502_11_gram49_right : Option (Grid 12) := box30502_11_gram49_rightRows.map Grid.ofRows
private theorem box30502_11_gram49_right_eq : splitChild? row30502Orientation.signs box30502_11_gram49_run0 0 0 0 5 (198603493282933) true = box30502_11_gram49_right := by decide +kernel

private def box30502_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram49_left.bind (run row30502Orientation.signs 32 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b06580939863906381b2b18290728261b0515431b621b68081607160216061507620b3206320312043759075b2659253425381b2b18260527532b051b62121505320))).map Grid.toRows)
private def box30502_11_gram50_run0 : Option (Grid 12) := box30502_11_gram50_run0Rows.map Grid.ofRows
private theorem box30502_11_gram50_run0_eq : (box30502_11_gram49_left.bind (run row30502Orientation.signs 32 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b06580939863906381b2b18290728261b0515431b621b68081607160216061507620b3206320312043759075b2659253425381b2b18260527532b051b62121505320)) = box30502_11_gram50_run0 := by decide +kernel

private def box30502_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram50_run0.bind (run row30502Orientation.signs 32 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b065))).map Grid.toRows)
private def box30502_11_gram50_run32 : Option (Grid 12) := box30502_11_gram50_run32Rows.map Grid.ofRows
private theorem box30502_11_gram50_run32_eq : (box30502_11_gram50_run0.bind (run row30502Orientation.signs 32 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b065)) = box30502_11_gram50_run32 := by decide +kernel

private def box30502_11_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram50_run32.bind (run row30502Orientation.signs 8 0x90747093409390839073986390634371))).map Grid.toRows)
private def box30502_11_gram50_run64 : Option (Grid 12) := box30502_11_gram50_run64Rows.map Grid.ofRows
private theorem box30502_11_gram50_run64_eq : (box30502_11_gram50_run32.bind (run row30502Orientation.signs 8 0x90747093409390839073986390634371)) = box30502_11_gram50_run64 := by decide +kernel

private theorem box30502_11_gram50_run : box30502_11_gram49_left.bind (run row30502Orientation.signs 72 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b06580939863906381b2b18290728261b0515431b621b68081607160216061507620b3206320312043759075b2659253425381b2b18260527532b051b62121505320) = box30502_11_gram50_run64 :=
  run_from_eq row30502Orientation.signs 32 40 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b06580939863906381b2b18290728261b0515431b621b68081607160216061507620b3206320312043759075b2659253425381b2b18260527532b051b62121505320 box30502_11_gram50_run0_eq (run_from_eq row30502Orientation.signs 32 8 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b065 box30502_11_gram50_run32_eq (box30502_11_gram50_run64_eq))

def box30502_11_gram50 : Tree 12 := .close 72 0x90747093409390839073986390634371806140519741316074ba63b89186b795b4957495b765b983b95381b2b492b982b382b18282615431b621b680816031604230b32063b8b38643959175b265b06580939863906381b2b18290728261b0515431b621b68081607160216061507620b3206320312043759075b2659253425381b2b18260527532b051b62121505320
private theorem box30502_11_gram50_checked : box30502_11_gram50.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram50_run (by decide +kernel)

private def box30502_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram49_right.bind (run row30502Orientation.signs 32 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a974807381b2b182873287618261b0515431b62185608160716021606150762063203120958643954375b265b065859381b2b18260527532b62185608160615021505320))).map Grid.toRows)
private def box30502_11_gram51_run0 : Option (Grid 12) := box30502_11_gram51_run0Rows.map Grid.ofRows
private theorem box30502_11_gram51_run0_eq : (box30502_11_gram49_right.bind (run row30502Orientation.signs 32 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a974807381b2b182873287618261b0515431b62185608160716021606150762063203120958643954375b265b065859381b2b18260527532b62185608160615021505320)) = box30502_11_gram51_run0 := by decide +kernel

private def box30502_11_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram51_run0.bind (run row30502Orientation.signs 32 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a9748073))).map Grid.toRows)
private def box30502_11_gram51_run32 : Option (Grid 12) := box30502_11_gram51_run32Rows.map Grid.ofRows
private theorem box30502_11_gram51_run32_eq : (box30502_11_gram51_run0.bind (run row30502Orientation.signs 32 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a9748073)) = box30502_11_gram51_run32 := by decide +kernel

private def box30502_11_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram51_run32.bind (run row30502Orientation.signs 19 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320))).map Grid.toRows)
private def box30502_11_gram51_run64 : Option (Grid 12) := box30502_11_gram51_run64Rows.map Grid.ofRows
private theorem box30502_11_gram51_run64_eq : (box30502_11_gram51_run32.bind (run row30502Orientation.signs 19 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320)) = box30502_11_gram51_run64 := by decide +kernel

private theorem box30502_11_gram51_run : box30502_11_gram49_right.bind (run row30502Orientation.signs 83 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a974807381b2b182873287618261b0515431b62185608160716021606150762063203120958643954375b265b065859381b2b18260527532b62185608160615021505320) = box30502_11_gram51_run64 :=
  run_from_eq row30502Orientation.signs 32 51 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a974807381b2b182873287618261b0515431b62185608160716021606150762063203120958643954375b265b065859381b2b18260527532b62185608160615021505320 box30502_11_gram51_run0_eq (run_from_eq row30502Orientation.signs 32 19 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a9748073 box30502_11_gram51_run32_eq (box30502_11_gram51_run64_eq))

def box30502_11_gram51 : Tree 12 := .close 83 0xb298b9a7b265a954a5b3986397539253b382b73282b1638182615431b621b68061808160b320a3b7a5979586318661b5b7954395b765b265b9838073975381b2b382b182873263818261b0515431b621b68085608160b32031209586b3864395b265a974807381b2b182873287618261b0515431b62185608160716021606150762063203120958643954375b265b065859381b2b18260527532b62185608160615021505320
private theorem box30502_11_gram51_checked : box30502_11_gram51.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram51_run (by decide +kernel)

def box30502_11_gram49 : Tree 12 := .split 4 0x5497975370325320 0 5 (198603493282933) box30502_11_gram50 box30502_11_gram51
private theorem box30502_11_gram49_checked : box30502_11_gram49.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram48_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram49_run box30502_11_gram49_left_eq box30502_11_gram49_right_eq box30502_11_gram50_checked box30502_11_gram51_checked

private def box30502_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram48_right.bind (run row30502Orientation.signs 32 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b265425381b2b182b0825431b680816061b54395b2654251b0515431b6214395b1825431b680816043105497439580939073986397539253907275327032632053203120))).map Grid.toRows)
private def box30502_11_gram52_run0 : Option (Grid 12) := box30502_11_gram52_run0Rows.map Grid.ofRows
private theorem box30502_11_gram52_run0_eq : (box30502_11_gram48_right.bind (run row30502Orientation.signs 32 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b265425381b2b182b0825431b680816061b54395b2654251b0515431b6214395b1825431b680816043105497439580939073986397539253907275327032632053203120)) = box30502_11_gram52_run0 := by decide +kernel

private def box30502_11_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram52_run0.bind (run row30502Orientation.signs 32 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b2654253))).map Grid.toRows)
private def box30502_11_gram52_run32 : Option (Grid 12) := box30502_11_gram52_run32Rows.map Grid.ofRows
private theorem box30502_11_gram52_run32_eq : (box30502_11_gram52_run0.bind (run row30502Orientation.signs 32 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b2654253)) = box30502_11_gram52_run32 := by decide +kernel

private def box30502_11_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram52_run32.bind (run row30502Orientation.signs 32 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431))).map Grid.toRows)
private def box30502_11_gram52_run64 : Option (Grid 12) := box30502_11_gram52_run64Rows.map Grid.ofRows
private theorem box30502_11_gram52_run64_eq : (box30502_11_gram52_run32.bind (run row30502Orientation.signs 32 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431)) = box30502_11_gram52_run64 := by decide +kernel

private def box30502_11_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram52_run64.bind (run row30502Orientation.signs 2 0x75baa5b9))).map Grid.toRows)
private def box30502_11_gram52_run96 : Option (Grid 12) := box30502_11_gram52_run96Rows.map Grid.ofRows
private theorem box30502_11_gram52_run96_eq : (box30502_11_gram52_run64.bind (run row30502Orientation.signs 2 0x75baa5b9)) = box30502_11_gram52_run96 := by decide +kernel

private theorem box30502_11_gram52_run : box30502_11_gram48_right.bind (run row30502Orientation.signs 98 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b265425381b2b182b0825431b680816061b54395b2654251b0515431b6214395b1825431b680816043105497439580939073986397539253907275327032632053203120) = box30502_11_gram52_run96 :=
  run_from_eq row30502Orientation.signs 32 66 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b265425381b2b182b0825431b680816061b54395b2654251b0515431b6214395b1825431b680816043105497439580939073986397539253907275327032632053203120 box30502_11_gram52_run0_eq (run_from_eq row30502Orientation.signs 32 34 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b2654253 box30502_11_gram52_run32_eq (run_from_eq row30502Orientation.signs 32 2 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431 box30502_11_gram52_run64_eq (box30502_11_gram52_run96_eq)))

def box30502_11_gram52 : Tree 12 := .close 98 0x75baa5b9b7a9b9a7a597b795a9545431a5b9b9a7a597b79543954375a954a5b9a597a9747453b982b9325431b32074bab795b49543954375b265b982b082b932b0515431b621b680b32074bab795b49543954375b265b182b932b0515431b621b680b32074bab795b495439581b2b492b982b182b082b932b0515431b3204395b265425381b2b182b0825431b680816061b54395b2654251b0515431b6214395b1825431b680816043105497439580939073986397539253907275327032632053203120
private theorem box30502_11_gram52_checked : box30502_11_gram52.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram52_run (by decide +kernel)

def box30502_11_gram48 : Tree 12 := .split 10 0xb680b051b182405181602160549781b260522150 2 3 (124640119678495) box30502_11_gram49 box30502_11_gram52
private theorem box30502_11_gram48_checked : box30502_11_gram48.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram48_run box30502_11_gram48_left_eq box30502_11_gram48_right_eq box30502_11_gram49_checked box30502_11_gram52_checked

def box30502_11_gram44 : Tree 12 := .split 1 0x7032 0 5 (188985872544159) box30502_11_gram45 box30502_11_gram48
private theorem box30502_11_gram44_checked : box30502_11_gram44.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram44_run box30502_11_gram44_left_eq box30502_11_gram44_right_eq box30502_11_gram45_checked box30502_11_gram48_checked

private def box30502_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram43_right.bind (run row30502Orientation.signs 32 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b6809230b3209086b2958093b982b932b051b1828160b32043109086809340515497908681b585939283975390729832703253203120))).map Grid.toRows)
private def box30502_11_gram53_run0 : Option (Grid 12) := box30502_11_gram53_run0Rows.map Grid.ofRows
private theorem box30502_11_gram53_run0_eq : (box30502_11_gram43_right.bind (run row30502Orientation.signs 32 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b6809230b3209086b2958093b982b932b051b1828160b32043109086809340515497908681b585939283975390729832703253203120)) = box30502_11_gram53_run0 := by decide +kernel

private def box30502_11_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram53_run0.bind (run row30502Orientation.signs 32 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b295))).map Grid.toRows)
private def box30502_11_gram53_run32 : Option (Grid 12) := box30502_11_gram53_run32Rows.map Grid.ofRows
private theorem box30502_11_gram53_run32_eq : (box30502_11_gram53_run0.bind (run row30502Orientation.signs 32 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b295)) = box30502_11_gram53_run32 := by decide +kernel

private def box30502_11_gram53_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram53_run32.bind (run row30502Orientation.signs 18 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082))).map Grid.toRows)
private def box30502_11_gram53_run64 : Option (Grid 12) := box30502_11_gram53_run64Rows.map Grid.ofRows
private theorem box30502_11_gram53_run64_eq : (box30502_11_gram53_run32.bind (run row30502Orientation.signs 18 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082)) = box30502_11_gram53_run64 := by decide +kernel

private theorem box30502_11_gram53_run : box30502_11_gram43_right.bind (run row30502Orientation.signs 82 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b6809230b3209086b2958093b982b932b051b1828160b32043109086809340515497908681b585939283975390729832703253203120) = box30502_11_gram53_run64 :=
  run_from_eq row30502Orientation.signs 32 50 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b6809230b3209086b2958093b982b932b051b1828160b32043109086809340515497908681b585939283975390729832703253203120 box30502_11_gram53_run0_eq (run_from_eq row30502Orientation.signs 32 18 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b295 box30502_11_gram53_run32_eq (box30502_11_gram53_run64_eq))

private def box30502_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram53_run64 0 0 0 5 (188985872544159) false).map Grid.toRows)
private def box30502_11_gram53_left : Option (Grid 12) := box30502_11_gram53_leftRows.map Grid.ofRows
private theorem box30502_11_gram53_left_eq : splitChild? row30502Orientation.signs box30502_11_gram53_run64 0 0 0 5 (188985872544159) false = box30502_11_gram53_left := by decide +kernel

private def box30502_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30502Orientation.signs box30502_11_gram53_run64 0 0 0 5 (188985872544159) true).map Grid.toRows)
private def box30502_11_gram53_right : Option (Grid 12) := box30502_11_gram53_rightRows.map Grid.ofRows
private theorem box30502_11_gram53_right_eq : splitChild? row30502Orientation.signs box30502_11_gram53_run64 0 0 0 5 (188985872544159) true = box30502_11_gram53_right := by decide +kernel

private def box30502_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram53_left.bind (run row30502Orientation.signs 11 0xb29892b3b293b983b392b982b932b3209253b0515320))).map Grid.toRows)
private def box30502_11_gram54_run0 : Option (Grid 12) := box30502_11_gram54_run0Rows.map Grid.ofRows
private theorem box30502_11_gram54_run0_eq : (box30502_11_gram53_left.bind (run row30502Orientation.signs 11 0xb29892b3b293b983b392b982b932b3209253b0515320)) = box30502_11_gram54_run0 := by decide +kernel

private theorem box30502_11_gram54_run : box30502_11_gram53_left.bind (run row30502Orientation.signs 11 0xb29892b3b293b983b392b982b932b3209253b0515320) = box30502_11_gram54_run0 :=
  box30502_11_gram54_run0_eq

def box30502_11_gram54 : Tree 12 := .close 11 0xb29892b3b293b983b392b982b932b3209253b0515320
private theorem box30502_11_gram54_checked : box30502_11_gram54.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box30502_11_gram54_run (by decide +kernel)

private def box30502_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram53_right.bind (run row30502Orientation.signs 32 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b05154318160216092304230b32063203120431063b9a5979086b7954395b2958093975392534253915381b2b982b1826052b9327532b05140515431b621b160816021509230b3205320))).map Grid.toRows)
private def box30502_11_gram55_run0 : Option (Grid 12) := box30502_11_gram55_run0Rows.map Grid.ofRows
private theorem box30502_11_gram55_run0_eq : (box30502_11_gram53_right.bind (run row30502Orientation.signs 32 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b05154318160216092304230b32063203120431063b9a5979086b7954395b2958093975392534253915381b2b982b1826052b9327532b05140515431b621b160816021509230b3205320)) = box30502_11_gram55_run0 := by decide +kernel

private def box30502_11_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram55_run0.bind (run row30502Orientation.signs 32 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b0515431816021609230))).map Grid.toRows)
private def box30502_11_gram55_run32 : Option (Grid 12) := box30502_11_gram55_run32Rows.map Grid.ofRows
private theorem box30502_11_gram55_run32_eq : (box30502_11_gram55_run0.bind (run row30502Orientation.signs 32 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b0515431816021609230)) = box30502_11_gram55_run32 := by decide +kernel

private def box30502_11_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram55_run32.bind (run row30502Orientation.signs 32 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395))).map Grid.toRows)
private def box30502_11_gram55_run64 : Option (Grid 12) := box30502_11_gram55_run64Rows.map Grid.ofRows
private theorem box30502_11_gram55_run64_eq : (box30502_11_gram55_run32.bind (run row30502Orientation.signs 32 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395)) = box30502_11_gram55_run64 := by decide +kernel

private def box30502_11_gram55_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram55_run64.bind (run row30502Orientation.signs 27 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b6808160))).map Grid.toRows)
private def box30502_11_gram55_run96 : Option (Grid 12) := box30502_11_gram55_run96Rows.map Grid.ofRows
private theorem box30502_11_gram55_run96_eq : (box30502_11_gram55_run64.bind (run row30502Orientation.signs 27 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b6808160)) = box30502_11_gram55_run96 := by decide +kernel

private theorem box30502_11_gram55_run : box30502_11_gram53_right.bind (run row30502Orientation.signs 123 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b05154318160216092304230b32063203120431063b9a5979086b7954395b2958093975392534253915381b2b982b1826052b9327532b05140515431b621b160816021509230b3205320) = box30502_11_gram55_run96 :=
  run_from_eq row30502Orientation.signs 32 91 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b05154318160216092304230b32063203120431063b9a5979086b7954395b2958093975392534253915381b2b982b1826052b9327532b05140515431b621b160816021509230b3205320 box30502_11_gram55_run0_eq (run_from_eq row30502Orientation.signs 32 59 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b0515431816021609230 box30502_11_gram55_run32_eq (run_from_eq row30502Orientation.signs 32 27 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395 box30502_11_gram55_run64_eq (box30502_11_gram55_run96_eq)))

def box30502_11_gram55 : Tree 12 := .close 123 0x71b9b7a99174a9545471716074baa5b971b970b9b7a991b561b5b795b4959174a95474537692b982b182b932b0515431b621b680816071609230b32074baa5b9908661b5b795b4954395b29543757194a95480939863b982b182b932b0515431b621b68081609230b32074ba6398908691b5b4954395b295a974809398637692b982b182b932b051543181609230b320312074ba63989086b4954395b2958093986381b2b492b982b182b932b05154318160216092304230b32063203120431063b9a5979086b7954395b2958093975392534253915381b2b982b1826052b9327532b05140515431b621b160816021509230b3205320
private theorem box30502_11_gram55_checked : box30502_11_gram55.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram53_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram55_run (by decide +kernel)

def box30502_11_gram53 : Tree 12 := .split 82 0x9086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b051b680b1609230b3209086b2958093b982b682b082b932b6809230b3209086b2958093b982b932b051b1828160b32043109086809340515497908681b585939283975390729832703253203120 0 5 (188985872544159) box30502_11_gram54 box30502_11_gram55
private theorem box30502_11_gram53_checked : box30502_11_gram53.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram53_run box30502_11_gram53_left_eq box30502_11_gram53_right_eq box30502_11_gram54_checked box30502_11_gram55_checked

def box30502_11_gram43 : Tree 12 := .split 8 0xb082b051b18281602160812060522150 2 3 (135656136264428) box30502_11_gram44 box30502_11_gram53
private theorem box30502_11_gram43_checked : box30502_11_gram43.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram41_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram43_run box30502_11_gram43_left_eq box30502_11_gram43_right_eq box30502_11_gram44_checked box30502_11_gram53_checked

def box30502_11_gram41 : Tree 12 := .split 2 0x81303120 0 5 (169750631066612) box30502_11_gram42 box30502_11_gram43
private theorem box30502_11_gram41_checked : box30502_11_gram41.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box30502_11_gram41_run box30502_11_gram41_left_eq box30502_11_gram41_right_eq box30502_11_gram42_checked box30502_11_gram43_checked

private def box30502_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30502_11_gram40_right.bind (run row30502Orientation.signs 1 0x9832))).map Grid.toRows)
private def box30502_11_gram56_run0 : Option (Grid 12) := box30502_11_gram56_run0Rows.map Grid.ofRows
private theorem box30502_11_gram56_run0_eq : (box30502_11_gram40_right.bind (run row30502Orientation.signs 1 0x9832)) = box30502_11_gram56_run0 := by decide +kernel

private theorem box30502_11_gram56_run : box30502_11_gram40_right.bind (run row30502Orientation.signs 1 0x9832) = box30502_11_gram56_run0 :=
  box30502_11_gram56_run0_eq

def box30502_11_gram56 : Tree 12 := .close 1 0x9832
private theorem box30502_11_gram56_checked : box30502_11_gram56.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box30502_11_gram56_run (by decide +kernel)

def box30502_11_gram40 : Tree 12 := .split 1 0x2160 2 3 (157688169436294) box30502_11_gram41 box30502_11_gram56
private theorem box30502_11_gram40_checked : box30502_11_gram40.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram40_run box30502_11_gram40_left_eq box30502_11_gram40_right_eq box30502_11_gram41_checked box30502_11_gram56_checked

def box30502_11_gram38 : Tree 12 := .split 2 0xb9869832 0 5 (131280148111517) box30502_11_gram39 box30502_11_gram40
theorem box30502_11_gram38_checked : box30502_11_gram38.checkToFrom row30502Orientation.signs (fun _ => false) box30502_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box30502_11_gram38_run box30502_11_gram38_left_eq box30502_11_gram38_right_eq box30502_11_gram39_checked box30502_11_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
