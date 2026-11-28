module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part121.Row27785Box10.Bounds

/-! # Gram checks for row 27785 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27785_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481))).map Grid.toRows)
private def box27785_10_gram1_run0 : Option (Grid 12) := box27785_10_gram1_run0Rows.map Grid.ofRows
private theorem box27785_10_gram1_run0_eq : (box27785_10_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481)) = box27785_10_gram1_run0 := by decide +kernel

private theorem box27785_10_gram1_run : box27785_10_gram0_left.bind (run row27785Orientation.signs 3 0x4287b1846481) = box27785_10_gram1_run0 :=
  box27785_10_gram1_run0_eq

private def box27785_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram1_run0 0 0 3 4 (93624108434646) false).map Grid.toRows)
private def box27785_10_gram1_left : Option (Grid 12) := box27785_10_gram1_leftRows.map Grid.ofRows
private theorem box27785_10_gram1_left_eq : splitChild? row27785Orientation.signs box27785_10_gram1_run0 0 0 3 4 (93624108434646) false = box27785_10_gram1_left := by decide +kernel

private def box27785_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram1_run0 0 0 3 4 (93624108434646) true).map Grid.toRows)
private def box27785_10_gram1_right : Option (Grid 12) := box27785_10_gram1_rightRows.map Grid.ofRows
private theorem box27785_10_gram1_right_eq : splitChild? row27785Orientation.signs box27785_10_gram1_run0 0 0 3 4 (93624108434646) true = box27785_10_gram1_right := by decide +kernel

private def box27785_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram1_left.bind (run row27785Orientation.signs 14 0xb4814390a095b384b1939043504395414390b38454a3914354314031))).map Grid.toRows)
private def box27785_10_gram2_run0 : Option (Grid 12) := box27785_10_gram2_run0Rows.map Grid.ofRows
private theorem box27785_10_gram2_run0_eq : (box27785_10_gram1_left.bind (run row27785Orientation.signs 14 0xb4814390a095b384b1939043504395414390b38454a3914354314031)) = box27785_10_gram2_run0 := by decide +kernel

private theorem box27785_10_gram2_run : box27785_10_gram1_left.bind (run row27785Orientation.signs 14 0xb4814390a095b384b1939043504395414390b38454a3914354314031) = box27785_10_gram2_run0 :=
  box27785_10_gram2_run0_eq

private def box27785_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram2_run0 0 0 4 8 (-135263976645225) false).map Grid.toRows)
private def box27785_10_gram2_left : Option (Grid 12) := box27785_10_gram2_leftRows.map Grid.ofRows
private theorem box27785_10_gram2_left_eq : splitChild? row27785Orientation.signs box27785_10_gram2_run0 0 0 4 8 (-135263976645225) false = box27785_10_gram2_left := by decide +kernel

private def box27785_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram2_run0 0 0 4 8 (-135263976645225) true).map Grid.toRows)
private def box27785_10_gram2_right : Option (Grid 12) := box27785_10_gram2_rightRows.map Grid.ofRows
private theorem box27785_10_gram2_right_eq : splitChild? row27785Orientation.signs box27785_10_gram2_run0 0 0 4 8 (-135263976645225) true = box27785_10_gram2_right := by decide +kernel

private def box27785_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184))).map Grid.toRows)
private def box27785_10_gram3_run0 : Option (Grid 12) := box27785_10_gram3_run0Rows.map Grid.ofRows
private theorem box27785_10_gram3_run0_eq : (box27785_10_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184)) = box27785_10_gram3_run0 := by decide +kernel

private theorem box27785_10_gram3_run : box27785_10_gram2_left.bind (run row27785Orientation.signs 3 0x93b1b384b184) = box27785_10_gram3_run0 :=
  box27785_10_gram3_run0_eq

def box27785_10_gram3 : Tree 12 := .close 3 0x93b1b384b184
private theorem box27785_10_gram3_checked : box27785_10_gram3.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram3_run (by decide +kernel)

private def box27785_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram2_right.bind (run row27785Orientation.signs 3 0xba74a274a784))).map Grid.toRows)
private def box27785_10_gram4_run0 : Option (Grid 12) := box27785_10_gram4_run0Rows.map Grid.ofRows
private theorem box27785_10_gram4_run0_eq : (box27785_10_gram2_right.bind (run row27785Orientation.signs 3 0xba74a274a784)) = box27785_10_gram4_run0 := by decide +kernel

private theorem box27785_10_gram4_run : box27785_10_gram2_right.bind (run row27785Orientation.signs 3 0xba74a274a784) = box27785_10_gram4_run0 :=
  box27785_10_gram4_run0_eq

private def box27785_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram4_run0 0 0 3 4 (72075950681435) false).map Grid.toRows)
private def box27785_10_gram4_left : Option (Grid 12) := box27785_10_gram4_leftRows.map Grid.ofRows
private theorem box27785_10_gram4_left_eq : splitChild? row27785Orientation.signs box27785_10_gram4_run0 0 0 3 4 (72075950681435) false = box27785_10_gram4_left := by decide +kernel

private def box27785_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram4_run0 0 0 3 4 (72075950681435) true).map Grid.toRows)
private def box27785_10_gram4_right : Option (Grid 12) := box27785_10_gram4_rightRows.map Grid.ofRows
private theorem box27785_10_gram4_right_eq : splitChild? row27785Orientation.signs box27785_10_gram4_run0 0 0 3 4 (72075950681435) true = box27785_10_gram4_right := by decide +kernel

private def box27785_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram4_left.bind (run row27785Orientation.signs 32 0x7532527132515341752132a02150a3b8a2b652b6a6b5a095ba85a685738585b475b485a475a471a4b584a15454a3b593a2735273b243a043954153414390ba40a94032404310a3b8ba85b485738575b473b485a475a450a4b084a354a05454a3b59380934093984395439143b043a04390434051b541954153415431))).map Grid.toRows)
private def box27785_10_gram5_run0 : Option (Grid 12) := box27785_10_gram5_run0Rows.map Grid.ofRows
private theorem box27785_10_gram5_run0_eq : (box27785_10_gram4_left.bind (run row27785Orientation.signs 32 0x7532527132515341752132a02150a3b8a2b652b6a6b5a095ba85a685738585b475b485a475a471a4b584a15454a3b593a2735273b243a043954153414390ba40a94032404310a3b8ba85b485738575b473b485a475a450a4b084a354a05454a3b59380934093984395439143b043a04390434051b541954153415431)) = box27785_10_gram5_run0 := by decide +kernel

private def box27785_10_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram5_run0.bind (run row27785Orientation.signs 30 0x7532527132515341752132a02150a3b8a2b652b6a6b5a095ba85a685738585b475b485a475a471a4b584a15454a3b593a2735273b243a04395415341))).map Grid.toRows)
private def box27785_10_gram5_run32 : Option (Grid 12) := box27785_10_gram5_run32Rows.map Grid.ofRows
private theorem box27785_10_gram5_run32_eq : (box27785_10_gram5_run0.bind (run row27785Orientation.signs 30 0x7532527132515341752132a02150a3b8a2b652b6a6b5a095ba85a685738585b475b485a475a471a4b584a15454a3b593a2735273b243a04395415341)) = box27785_10_gram5_run32 := by decide +kernel

private theorem box27785_10_gram5_run : box27785_10_gram4_left.bind (run row27785Orientation.signs 62 0x7532527132515341752132a02150a3b8a2b652b6a6b5a095ba85a685738585b475b485a475a471a4b584a15454a3b593a2735273b243a043954153414390ba40a94032404310a3b8ba85b485738575b473b485a475a450a4b084a354a05454a3b59380934093984395439143b043a04390434051b541954153415431) = box27785_10_gram5_run32 :=
  run_from_eq row27785Orientation.signs 32 30 0x7532527132515341752132a02150a3b8a2b652b6a6b5a095ba85a685738585b475b485a475a471a4b584a15454a3b593a2735273b243a043954153414390ba40a94032404310a3b8ba85b485738575b473b485a475a450a4b084a354a05454a3b59380934093984395439143b043a04390434051b541954153415431 box27785_10_gram5_run0_eq (box27785_10_gram5_run32_eq)

def box27785_10_gram5 : Tree 12 := .close 62 0x7532527132515341752132a02150a3b8a2b652b6a6b5a095ba85a685738585b475b485a475a471a4b584a15454a3b593a2735273b243a043954153414390ba40a94032404310a3b8ba85b485738575b473b485a475a450a4b084a354a05454a3b59380934093984395439143b043a04390434051b541954153415431
private theorem box27785_10_gram5_checked : box27785_10_gram5.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram5_run (by decide +kernel)

private def box27785_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8ba74a193a04376b2ba40a940a3b8b7a861b752b6ba74b490ba40b240b043b54142b0b490b240b276b193b043b490b384b0849143b043a043904380434031))).map Grid.toRows)
private def box27785_10_gram6_run0 : Option (Grid 12) := box27785_10_gram6_run0Rows.map Grid.ofRows
private theorem box27785_10_gram6_run0_eq : (box27785_10_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8ba74a193a04376b2ba40a940a3b8b7a861b752b6ba74b490ba40b240b043b54142b0b490b240b276b193b043b490b384b0849143b043a043904380434031)) = box27785_10_gram6_run0 := by decide +kernel

private theorem box27785_10_gram6_run : box27785_10_gram4_right.bind (run row27785Orientation.signs 32 0xa3b8ba74a193a04376b2ba40a940a3b8b7a861b752b6ba74b490ba40b240b043b54142b0b490b240b276b193b043b490b384b0849143b043a043904380434031) = box27785_10_gram6_run0 :=
  box27785_10_gram6_run0_eq

private def box27785_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram6_run0 0 0 4 8 (-121848722856630) false).map Grid.toRows)
private def box27785_10_gram6_left : Option (Grid 12) := box27785_10_gram6_leftRows.map Grid.ofRows
private theorem box27785_10_gram6_left_eq : splitChild? row27785Orientation.signs box27785_10_gram6_run0 0 0 4 8 (-121848722856630) false = box27785_10_gram6_left := by decide +kernel

private def box27785_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27785Orientation.signs box27785_10_gram6_run0 0 0 4 8 (-121848722856630) true).map Grid.toRows)
private def box27785_10_gram6_right : Option (Grid 12) := box27785_10_gram6_rightRows.map Grid.ofRows
private theorem box27785_10_gram6_right_eq : splitChild? row27785Orientation.signs box27785_10_gram6_run0 0 0 4 8 (-121848722856630) true = box27785_10_gram6_right := by decide +kernel

private def box27785_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram6_left.bind (run row27785Orientation.signs 17 0x52b65273b543b490b2403240428775b473b475a473a4a784b384b08454a38043b481))).map Grid.toRows)
private def box27785_10_gram7_run0 : Option (Grid 12) := box27785_10_gram7_run0Rows.map Grid.ofRows
private theorem box27785_10_gram7_run0_eq : (box27785_10_gram6_left.bind (run row27785Orientation.signs 17 0x52b65273b543b490b2403240428775b473b475a473a4a784b384b08454a38043b481)) = box27785_10_gram7_run0 := by decide +kernel

private theorem box27785_10_gram7_run : box27785_10_gram6_left.bind (run row27785Orientation.signs 17 0x52b65273b543b490b2403240428775b473b475a473a4a784b384b08454a38043b481) = box27785_10_gram7_run0 :=
  box27785_10_gram7_run0_eq

def box27785_10_gram7 : Tree 12 := .close 17 0x52b65273b543b490b2403240428775b473b475a473a4a784b384b08454a38043b481
private theorem box27785_10_gram7_checked : box27785_10_gram7.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box27785_10_gram7_run (by decide +kernel)

private def box27785_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram6_right.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a043753286717351a051ba403240a3b873b475a470a4ba74a27454a35273a143a0437351a05153413270ba40a3b8b7a873a875a473a470a4a784a18454a3a143a043ba40))).map Grid.toRows)
private def box27785_10_gram8_run0 : Option (Grid 12) := box27785_10_gram8_run0Rows.map Grid.ofRows
private theorem box27785_10_gram8_run0_eq : (box27785_10_gram6_right.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a043753286717351a051ba403240a3b873b475a470a4ba74a27454a35273a143a0437351a05153413270ba40a3b8b7a873a875a473a470a4a784a18454a3a143a043ba40)) = box27785_10_gram8_run0 := by decide +kernel

private def box27785_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram8_run0.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a0437532))).map Grid.toRows)
private def box27785_10_gram8_run32 : Option (Grid 12) := box27785_10_gram8_run32Rows.map Grid.ofRows
private theorem box27785_10_gram8_run32_eq : (box27785_10_gram8_run0.bind (run row27785Orientation.signs 32 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a0437532)) = box27785_10_gram8_run32 := by decide +kernel

private def box27785_10_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram8_run32.bind (run row27785Orientation.signs 18 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8))).map Grid.toRows)
private def box27785_10_gram8_run64 : Option (Grid 12) := box27785_10_gram8_run64Rows.map Grid.ofRows
private theorem box27785_10_gram8_run64_eq : (box27785_10_gram8_run32.bind (run row27785Orientation.signs 18 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8)) = box27785_10_gram8_run64 := by decide +kernel

private theorem box27785_10_gram8_run : box27785_10_gram6_right.bind (run row27785Orientation.signs 82 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a043753286717351a051ba403240a3b873b475a470a4ba74a27454a35273a143a0437351a05153413270ba40a3b8b7a873a875a473a470a4a784a18454a3a143a043ba40) = box27785_10_gram8_run64 :=
  run_from_eq row27785Orientation.signs 32 50 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a043753286717351a051ba403240a3b873b475a470a4ba74a27454a35273a143a0437351a05153413270ba40a3b8b7a873a875a473a470a4a784a18454a3a143a043ba40 box27785_10_gram8_run0_eq (run_from_eq row27785Orientation.signs 32 18 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a0437532 box27785_10_gram8_run32_eq (box27785_10_gram8_run64_eq))

def box27785_10_gram8 : Tree 12 := .close 82 0xb16061b7b076617560b475a471a470a4b06454a3a14360727562706276b1a0517620a3b8b7a86485617560b485a475a471a470a4ba7454a35273a1436072753286b176b164517351a051ba40a3b8b7a8617575a471a454a352a3a273a253a143a043753286717351a051ba403240a3b873b475a470a4ba74a27454a35273a143a0437351a05153413270ba40a3b8b7a873a875a473a470a4a784a18454a3a143a043ba40
private theorem box27785_10_gram8_checked : box27785_10_gram8.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram8_run (by decide +kernel)

def box27785_10_gram6 : Tree 12 := .split 32 0xa3b8ba74a193a04376b2ba40a940a3b8b7a861b752b6ba74b490ba40b240b043b54142b0b490b240b276b193b043b490b384b0849143b043a043904380434031 4 8 (-121848722856630) box27785_10_gram7 box27785_10_gram8
private theorem box27785_10_gram6_checked : box27785_10_gram6.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram4_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram6_run box27785_10_gram6_left_eq box27785_10_gram6_right_eq box27785_10_gram7_checked box27785_10_gram8_checked

def box27785_10_gram4 : Tree 12 := .split 3 0xba74a274a784 3 4 (72075950681435) box27785_10_gram5 box27785_10_gram6
private theorem box27785_10_gram4_checked : box27785_10_gram4.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27785_10_gram4_run box27785_10_gram4_left_eq box27785_10_gram4_right_eq box27785_10_gram5_checked box27785_10_gram6_checked

def box27785_10_gram2 : Tree 12 := .split 14 0xb4814390a095b384b1939043504395414390b38454a3914354314031 4 8 (-135263976645225) box27785_10_gram3 box27785_10_gram4
private theorem box27785_10_gram2_checked : box27785_10_gram2.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram2_run box27785_10_gram2_left_eq box27785_10_gram2_right_eq box27785_10_gram3_checked box27785_10_gram4_checked

private def box27785_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27785_10_gram1_right.bind (run row27785Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27785_10_gram9_run0 : Option (Grid 12) := box27785_10_gram9_run0Rows.map Grid.ofRows
private theorem box27785_10_gram9_run0_eq : (box27785_10_gram1_right.bind (run row27785Orientation.signs 1 0xb384)) = box27785_10_gram9_run0 := by decide +kernel

private theorem box27785_10_gram9_run : box27785_10_gram1_right.bind (run row27785Orientation.signs 1 0xb384) = box27785_10_gram9_run0 :=
  box27785_10_gram9_run0_eq

def box27785_10_gram9 : Tree 12 := .close 1 0xb384
private theorem box27785_10_gram9_checked : box27785_10_gram9.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box27785_10_gram9_run (by decide +kernel)

def box27785_10_gram1 : Tree 12 := .split 3 0x4287b1846481 3 4 (93624108434646) box27785_10_gram2 box27785_10_gram9
theorem box27785_10_gram1_checked : box27785_10_gram1.checkToFrom row27785Orientation.signs (fun _ => false) box27785_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27785_10_gram1_run box27785_10_gram1_left_eq box27785_10_gram1_right_eq box27785_10_gram2_checked box27785_10_gram9_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
