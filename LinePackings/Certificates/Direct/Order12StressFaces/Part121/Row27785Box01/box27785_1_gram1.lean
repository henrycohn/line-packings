module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box01.Bounds

/-! # Gram checks for row 27785 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram0_left.bind (run row27785Orientation.signs 1 0x6481))).map Grid.toRows)
private def box27785_1_gram1_run0 : Option (Grid 12) := box27785_1_gram1_run0Rows.map Grid.ofRows
private theorem box27785_1_gram1_run0_eq : (box27785_1_gram0_left.bind (run row27785Orientation.signs 1 0x6481)) = box27785_1_gram1_run0 := by decide +kernel

private theorem box27785_1_gram1_run : box27785_1_gram0_left.bind (run row27785Orientation.signs 1 0x6481) = box27785_1_gram1_run0 :=
  box27785_1_gram1_run0_eq

private def box27785_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram1_run0 0 0 3 4 (92645990112046) false).map Grid.toRows)
private def box27785_1_gram1_left : Option (Grid 12) := box27785_1_gram1_leftRows.map Grid.ofRows
private theorem box27785_1_gram1_left_eq : splitChild? row27785Orientation.signs box27785_1_gram1_run0 0 0 3 4 (92645990112046) false = box27785_1_gram1_left := by decide +kernel

private def box27785_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram1_run0 0 0 3 4 (92645990112046) true).map Grid.toRows)
private def box27785_1_gram1_right : Option (Grid 12) := box27785_1_gram1_rightRows.map Grid.ofRows
private theorem box27785_1_gram1_right_eq : splitChild? row27785Orientation.signs box27785_1_gram1_run0 0 0 3 4 (92645990112046) true = box27785_1_gram1_right := by decide +kernel

private def box27785_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram1_left.bind (run row27785Orientation.signs 16 0xb083b1938043a051503140314287b38491435043b48143515341a15454a35431))).map Grid.toRows)
private def box27785_1_gram2_run0 : Option (Grid 12) := box27785_1_gram2_run0Rows.map Grid.ofRows
private theorem box27785_1_gram2_run0_eq : (box27785_1_gram1_left.bind (run row27785Orientation.signs 16 0xb083b1938043a051503140314287b38491435043b48143515341a15454a35431)) = box27785_1_gram2_run0 := by decide +kernel

private theorem box27785_1_gram2_run : box27785_1_gram1_left.bind (run row27785Orientation.signs 16 0xb083b1938043a051503140314287b38491435043b48143515341a15454a35431) = box27785_1_gram2_run0 :=
  box27785_1_gram2_run0_eq

private def box27785_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram2_run0 0 0 4 8 (-140188902808623) false).map Grid.toRows)
private def box27785_1_gram2_left : Option (Grid 12) := box27785_1_gram2_leftRows.map Grid.ofRows
private theorem box27785_1_gram2_left_eq : splitChild? row27785Orientation.signs box27785_1_gram2_run0 0 0 4 8 (-140188902808623) false = box27785_1_gram2_left := by decide +kernel

private def box27785_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram2_run0 0 0 4 8 (-140188902808623) true).map Grid.toRows)
private def box27785_1_gram2_right : Option (Grid 12) := box27785_1_gram2_rightRows.map Grid.ofRows
private theorem box27785_1_gram2_right_eq : splitChild? row27785Orientation.signs box27785_1_gram2_run0 0 0 4 8 (-140188902808623) true = box27785_1_gram2_right := by decide +kernel

private def box27785_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram2_left.bind (run row27785Orientation.signs 3 0x918498b3b384))).map Grid.toRows)
private def box27785_1_gram3_run0 : Option (Grid 12) := box27785_1_gram3_run0Rows.map Grid.ofRows
private theorem box27785_1_gram3_run0_eq : (box27785_1_gram2_left.bind (run row27785Orientation.signs 3 0x918498b3b384)) = box27785_1_gram3_run0 := by decide +kernel

private theorem box27785_1_gram3_run : box27785_1_gram2_left.bind (run row27785Orientation.signs 3 0x918498b3b384) = box27785_1_gram3_run0 :=
  box27785_1_gram3_run0_eq

def box27785_1_gram3 : Tree 12 := .close 3 0x918498b3b384
private theorem box27785_1_gram3_checked : box27785_1_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram3_run (by decide +kernel)

private def box27785_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram2_right.bind (run row27785Orientation.signs 5 0xb490b08485a480a4a784))).map Grid.toRows)
private def box27785_1_gram4_run0 : Option (Grid 12) := box27785_1_gram4_run0Rows.map Grid.ofRows
private theorem box27785_1_gram4_run0_eq : (box27785_1_gram2_right.bind (run row27785Orientation.signs 5 0xb490b08485a480a4a784)) = box27785_1_gram4_run0 := by decide +kernel

private theorem box27785_1_gram4_run : box27785_1_gram2_right.bind (run row27785Orientation.signs 5 0xb490b08485a480a4a784) = box27785_1_gram4_run0 :=
  box27785_1_gram4_run0_eq

private def box27785_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram4_run0 0 0 3 4 (74822320391115) false).map Grid.toRows)
private def box27785_1_gram4_left : Option (Grid 12) := box27785_1_gram4_leftRows.map Grid.ofRows
private theorem box27785_1_gram4_left_eq : splitChild? row27785Orientation.signs box27785_1_gram4_run0 0 0 3 4 (74822320391115) false = box27785_1_gram4_left := by decide +kernel

private def box27785_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram4_run0 0 0 3 4 (74822320391115) true).map Grid.toRows)
private def box27785_1_gram4_right : Option (Grid 12) := box27785_1_gram4_rightRows.map Grid.ofRows
private theorem box27785_1_gram4_right_eq : splitChild? row27785Orientation.signs box27785_1_gram4_run0 0 0 3 4 (74822320391115) true = box27785_1_gram4_right := by decide +kernel

private def box27785_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram4_left.bind (run row27785Orientation.signs 23 0x706276b160b996a561a5a68585a471a470a4b084a954a154a054805454a39543b043a04390439541534154314031))).map Grid.toRows)
private def box27785_1_gram5_run0 : Option (Grid 12) := box27785_1_gram5_run0Rows.map Grid.ofRows
private theorem box27785_1_gram5_run0_eq : (box27785_1_gram4_left.bind (run row27785Orientation.signs 23 0x706276b160b996a561a5a68585a471a470a4b084a954a154a054805454a39543b043a04390439541534154314031)) = box27785_1_gram5_run0 := by decide +kernel

private theorem box27785_1_gram5_run : box27785_1_gram4_left.bind (run row27785Orientation.signs 23 0x706276b160b996a561a5a68585a471a470a4b084a954a154a054805454a39543b043a04390439541534154314031) = box27785_1_gram5_run0 :=
  box27785_1_gram5_run0_eq

def box27785_1_gram5 : Tree 12 := .close 23 0x706276b160b996a561a5a68585a471a470a4b084a954a154a054805454a39543b043a04390439541534154314031
private theorem box27785_1_gram5_checked : box27785_1_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram5_run (by decide +kernel)

private def box27785_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram4_right.bind (run row27785Orientation.signs 32 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a470a4ba74a05454a3a043b072ba40a3b8b7a864b775b4ba74a27442b0b490ba40b193b083b543b0436072b49070a4b384b084a0549143b043a043904380434031))).map Grid.toRows)
private def box27785_1_gram6_run0 : Option (Grid 12) := box27785_1_gram6_run0Rows.map Grid.ofRows
private theorem box27785_1_gram6_run0_eq : (box27785_1_gram4_right.bind (run row27785Orientation.signs 32 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a470a4ba74a05454a3a043b072ba40a3b8b7a864b775b4ba74a27442b0b490ba40b193b083b543b0436072b49070a4b384b084a0549143b043a043904380434031)) = box27785_1_gram6_run0 := by decide +kernel

private def box27785_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram6_run0.bind (run row27785Orientation.signs 32 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a4))).map Grid.toRows)
private def box27785_1_gram6_run32 : Option (Grid 12) := box27785_1_gram6_run32Rows.map Grid.ofRows
private theorem box27785_1_gram6_run32_eq : (box27785_1_gram6_run0.bind (run row27785Orientation.signs 32 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a4)) = box27785_1_gram6_run32 := by decide +kernel

private def box27785_1_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram6_run32.bind (run row27785Orientation.signs 18 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba40))).map Grid.toRows)
private def box27785_1_gram6_run64 : Option (Grid 12) := box27785_1_gram6_run64Rows.map Grid.ofRows
private theorem box27785_1_gram6_run64_eq : (box27785_1_gram6_run32.bind (run row27785Orientation.signs 18 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba40)) = box27785_1_gram6_run64 := by decide +kernel

private theorem box27785_1_gram6_run : box27785_1_gram4_right.bind (run row27785Orientation.signs 82 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a470a4ba74a05454a3a043b072ba40a3b8b7a864b775b4ba74a27442b0b490ba40b193b083b543b0436072b49070a4b384b084a0549143b043a043904380434031) = box27785_1_gram6_run64 :=
  run_from_eq row27785Orientation.signs 32 50 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a470a4ba74a05454a3a043b072ba40a3b8b7a864b775b4ba74a27442b0b490ba40b193b083b543b0436072b49070a4b384b084a0549143b043a043904380434031 box27785_1_gram6_run0_eq (run_from_eq row27785Orientation.signs 32 18 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a4 box27785_1_gram6_run32_eq (box27785_1_gram6_run64_eq))

def box27785_1_gram6 : Tree 12 := .close 82 0xb0646072706276b1b7a864b7617575a471a4ba74a15454a375327351b49064506150ba4032407620a3b8b7a852b660b475a470a4ba74a05454a3b59352739543a143b072607273519541534142b032a0b4906450ba40a240a3b8b7a864b773b460b475a470a4ba74a05454a3a043b072ba40a3b8b7a864b775b4ba74a27442b0b490ba40b193b083b543b0436072b49070a4b384b084a0549143b043a043904380434031
private theorem box27785_1_gram6_checked : box27785_1_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram6_run (by decide +kernel)

def box27785_1_gram4 : Tree 12 := .split 5 0xb490b08485a480a4a784 3 4 (74822320391115) box27785_1_gram5 box27785_1_gram6
private theorem box27785_1_gram4_checked : box27785_1_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram4_run box27785_1_gram4_left_eq box27785_1_gram4_right_eq box27785_1_gram5_checked box27785_1_gram6_checked

def box27785_1_gram2 : Tree 12 := .split 16 0xb083b1938043a051503140314287b38491435043b48143515341a15454a35431 4 8 (-140188902808623) box27785_1_gram3 box27785_1_gram4
private theorem box27785_1_gram2_checked : box27785_1_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram2_run box27785_1_gram2_left_eq box27785_1_gram2_right_eq box27785_1_gram3_checked box27785_1_gram4_checked

private def box27785_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram1_right.bind (run row27785Orientation.signs 22 0x75a3b49073a4a784b193b083914384308043403143b975a4a784b4908430b08380435431403143b9b384b483))).map Grid.toRows)
private def box27785_1_gram7_run0 : Option (Grid 12) := box27785_1_gram7_run0Rows.map Grid.ofRows
private theorem box27785_1_gram7_run0_eq : (box27785_1_gram1_right.bind (run row27785Orientation.signs 22 0x75a3b49073a4a784b193b083914384308043403143b975a4a784b4908430b08380435431403143b9b384b483)) = box27785_1_gram7_run0 := by decide +kernel

private theorem box27785_1_gram7_run : box27785_1_gram1_right.bind (run row27785Orientation.signs 22 0x75a3b49073a4a784b193b083914384308043403143b975a4a784b4908430b08380435431403143b9b384b483) = box27785_1_gram7_run0 :=
  box27785_1_gram7_run0_eq

private def box27785_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram7_run0 0 0 4 8 (-125216879076575) false).map Grid.toRows)
private def box27785_1_gram7_left : Option (Grid 12) := box27785_1_gram7_leftRows.map Grid.ofRows
private theorem box27785_1_gram7_left_eq : splitChild? row27785Orientation.signs box27785_1_gram7_run0 0 0 4 8 (-125216879076575) false = box27785_1_gram7_left := by decide +kernel

private def box27785_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_1_gram7_run0 0 0 4 8 (-125216879076575) true).map Grid.toRows)
private def box27785_1_gram7_right : Option (Grid 12) := box27785_1_gram7_rightRows.map Grid.ofRows
private theorem box27785_1_gram7_right_eq : splitChild? row27785Orientation.signs box27785_1_gram7_run0 0 0 4 8 (-125216879076575) true = box27785_1_gram7_right := by decide +kernel

private def box27785_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram7_left.bind (run row27785Orientation.signs 1 0x8043))).map Grid.toRows)
private def box27785_1_gram8_run0 : Option (Grid 12) := box27785_1_gram8_run0Rows.map Grid.ofRows
private theorem box27785_1_gram8_run0_eq : (box27785_1_gram7_left.bind (run row27785Orientation.signs 1 0x8043)) = box27785_1_gram8_run0 := by decide +kernel

private theorem box27785_1_gram8_run : box27785_1_gram7_left.bind (run row27785Orientation.signs 1 0x8043) = box27785_1_gram8_run0 :=
  box27785_1_gram8_run0_eq

def box27785_1_gram8 : Tree 12 := .close 1 0x8043
private theorem box27785_1_gram8_checked : box27785_1_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box27785_1_gram8_run (by decide +kernel)

private def box27785_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_1_gram7_right.bind (run row27785Orientation.signs 31 0x21b6b276b176617571a475a376b27532b240324021303210a3b8a1b842b761b721b761a573a471a4ba7452737531a1b8b7a873a8ba84a7847384b184ba74))).map Grid.toRows)
private def box27785_1_gram9_run0 : Option (Grid 12) := box27785_1_gram9_run0Rows.map Grid.ofRows
private theorem box27785_1_gram9_run0_eq : (box27785_1_gram7_right.bind (run row27785Orientation.signs 31 0x21b6b276b176617571a475a376b27532b240324021303210a3b8a1b842b761b721b761a573a471a4ba7452737531a1b8b7a873a8ba84a7847384b184ba74)) = box27785_1_gram9_run0 := by decide +kernel

private theorem box27785_1_gram9_run : box27785_1_gram7_right.bind (run row27785Orientation.signs 31 0x21b6b276b176617571a475a376b27532b240324021303210a3b8a1b842b761b721b761a573a471a4ba7452737531a1b8b7a873a8ba84a7847384b184ba74) = box27785_1_gram9_run0 :=
  box27785_1_gram9_run0_eq

def box27785_1_gram9 : Tree 12 := .close 31 0x21b6b276b176617571a475a376b27532b240324021303210a3b8a1b842b761b721b761a573a471a4ba7452737531a1b8b7a873a8ba84a7847384b184ba74
private theorem box27785_1_gram9_checked : box27785_1_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram7_right = true :=
  Tree.checkToFrom_close_eq box27785_1_gram9_run (by decide +kernel)

def box27785_1_gram7 : Tree 12 := .split 22 0x75a3b49073a4a784b193b083914384308043403143b975a4a784b4908430b08380435431403143b9b384b483 4 8 (-125216879076575) box27785_1_gram8 box27785_1_gram9
private theorem box27785_1_gram7_checked : box27785_1_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box27785_1_gram7_run box27785_1_gram7_left_eq box27785_1_gram7_right_eq box27785_1_gram8_checked box27785_1_gram9_checked

def box27785_1_gram1 : Tree 12 := .split 1 0x6481 3 4 (92645990112046) box27785_1_gram2 box27785_1_gram7
theorem box27785_1_gram1_checked : box27785_1_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_1_gram1_run box27785_1_gram1_left_eq box27785_1_gram1_right_eq box27785_1_gram2_checked box27785_1_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
