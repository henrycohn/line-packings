module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box07.Bounds

/-! # Gram checks for row 27970 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_7_gram13_run : box27970_7_gram12_left.bind (run row27970Orientation.signs 0 0x0) = box27970_7_gram12_left :=
  run_from_zero row27970Orientation.signs 0 box27970_7_gram12_left

private def box27970_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram12_left 0 0 3 11 (-137144582048528) false).map Grid.toRows)
private def box27970_7_gram13_left : Option (Grid 12) := box27970_7_gram13_leftRows.map Grid.ofRows
private theorem box27970_7_gram13_left_eq : splitChild? row27970Orientation.signs box27970_7_gram12_left 0 0 3 11 (-137144582048528) false = box27970_7_gram13_left := by decide +kernel

private def box27970_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram12_left 0 0 3 11 (-137144582048528) true).map Grid.toRows)
private def box27970_7_gram13_right : Option (Grid 12) := box27970_7_gram13_rightRows.map Grid.ofRows
private theorem box27970_7_gram13_right_eq : splitChild? row27970Orientation.signs box27970_7_gram12_left 0 0 3 11 (-137144582048528) true = box27970_7_gram13_right := by decide +kernel

private def box27970_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram13_left.bind (run row27970Orientation.signs 6 0xb08361b38093918363b998b3))).map Grid.toRows)
private def box27970_7_gram14_run0 : Option (Grid 12) := box27970_7_gram14_run0Rows.map Grid.ofRows
private theorem box27970_7_gram14_run0_eq : (box27970_7_gram13_left.bind (run row27970Orientation.signs 6 0xb08361b38093918363b998b3)) = box27970_7_gram14_run0 := by decide +kernel

private theorem box27970_7_gram14_run : box27970_7_gram13_left.bind (run row27970Orientation.signs 6 0xb08361b38093918363b998b3) = box27970_7_gram14_run0 :=
  box27970_7_gram14_run0_eq

private def box27970_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram14_run0 0 0 1 11 (36217506134545) false).map Grid.toRows)
private def box27970_7_gram14_left : Option (Grid 12) := box27970_7_gram14_leftRows.map Grid.ofRows
private theorem box27970_7_gram14_left_eq : splitChild? row27970Orientation.signs box27970_7_gram14_run0 0 0 1 11 (36217506134545) false = box27970_7_gram14_left := by decide +kernel

private def box27970_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram14_run0 0 0 1 11 (36217506134545) true).map Grid.toRows)
private def box27970_7_gram14_right : Option (Grid 12) := box27970_7_gram14_rightRows.map Grid.ofRows
private theorem box27970_7_gram14_right_eq : splitChild? row27970Orientation.signs box27970_7_gram14_run0 0 0 1 11 (36217506134545) true = box27970_7_gram14_right := by decide +kernel

private def box27970_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram14_left.bind (run row27970Orientation.signs 8 0x96a5659861b4b08385b180b1b451b031))).map Grid.toRows)
private def box27970_7_gram15_run0 : Option (Grid 12) := box27970_7_gram15_run0Rows.map Grid.ofRows
private theorem box27970_7_gram15_run0_eq : (box27970_7_gram14_left.bind (run row27970Orientation.signs 8 0x96a5659861b4b08385b180b1b451b031)) = box27970_7_gram15_run0 := by decide +kernel

private theorem box27970_7_gram15_run : box27970_7_gram14_left.bind (run row27970Orientation.signs 8 0x96a5659861b4b08385b180b1b451b031) = box27970_7_gram15_run0 :=
  box27970_7_gram15_run0_eq

private def box27970_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram15_run0 0 0 3 11 (-148744380106103) false).map Grid.toRows)
private def box27970_7_gram15_left : Option (Grid 12) := box27970_7_gram15_leftRows.map Grid.ofRows
private theorem box27970_7_gram15_left_eq : splitChild? row27970Orientation.signs box27970_7_gram15_run0 0 0 3 11 (-148744380106103) false = box27970_7_gram15_left := by decide +kernel

private def box27970_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram15_run0 0 0 3 11 (-148744380106103) true).map Grid.toRows)
private def box27970_7_gram15_right : Option (Grid 12) := box27970_7_gram15_rightRows.map Grid.ofRows
private theorem box27970_7_gram15_right_eq : splitChild? row27970Orientation.signs box27970_7_gram15_run0 0 0 3 11 (-148744380106103) true = box27970_7_gram15_right := by decide +kernel

private def box27970_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram15_left.bind (run row27970Orientation.signs 5 0x63b9968198b391b361b3))).map Grid.toRows)
private def box27970_7_gram16_run0 : Option (Grid 12) := box27970_7_gram16_run0Rows.map Grid.ofRows
private theorem box27970_7_gram16_run0_eq : (box27970_7_gram15_left.bind (run row27970Orientation.signs 5 0x63b9968198b391b361b3)) = box27970_7_gram16_run0 := by decide +kernel

private theorem box27970_7_gram16_run : box27970_7_gram15_left.bind (run row27970Orientation.signs 5 0x63b9968198b391b361b3) = box27970_7_gram16_run0 :=
  box27970_7_gram16_run0_eq

private def box27970_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram16_run0 0 0 1 11 (28682053803662) false).map Grid.toRows)
private def box27970_7_gram16_left : Option (Grid 12) := box27970_7_gram16_leftRows.map Grid.ofRows
private theorem box27970_7_gram16_left_eq : splitChild? row27970Orientation.signs box27970_7_gram16_run0 0 0 1 11 (28682053803662) false = box27970_7_gram16_left := by decide +kernel

private def box27970_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram16_run0 0 0 1 11 (28682053803662) true).map Grid.toRows)
private def box27970_7_gram16_right : Option (Grid 12) := box27970_7_gram16_rightRows.map Grid.ofRows
private theorem box27970_7_gram16_right_eq : splitChild? row27970Orientation.signs box27970_7_gram16_run0 0 0 1 11 (28682053803662) true = box27970_7_gram16_right := by decide +kernel

private def box27970_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram16_left.bind (run row27970Orientation.signs 11 0x706276b170b160b1b781619871b461b4b781b451b031))).map Grid.toRows)
private def box27970_7_gram17_run0 : Option (Grid 12) := box27970_7_gram17_run0Rows.map Grid.ofRows
private theorem box27970_7_gram17_run0_eq : (box27970_7_gram16_left.bind (run row27970Orientation.signs 11 0x706276b170b160b1b781619871b461b4b781b451b031)) = box27970_7_gram17_run0 := by decide +kernel

private theorem box27970_7_gram17_run : box27970_7_gram16_left.bind (run row27970Orientation.signs 11 0x706276b170b160b1b781619871b461b4b781b451b031) = box27970_7_gram17_run0 :=
  box27970_7_gram17_run0_eq

def box27970_7_gram17 : Tree 12 := .close 11 0x706276b170b160b1b781619871b461b4b781b451b031
private theorem box27970_7_gram17_checked : box27970_7_gram17.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram17_run (by decide +kernel)

private def box27970_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram16_right.bind (run row27970Orientation.signs 11 0x706276b170b160b1b78171b461b461b3b781b451b031))).map Grid.toRows)
private def box27970_7_gram18_run0 : Option (Grid 12) := box27970_7_gram18_run0Rows.map Grid.ofRows
private theorem box27970_7_gram18_run0_eq : (box27970_7_gram16_right.bind (run row27970Orientation.signs 11 0x706276b170b160b1b78171b461b461b3b781b451b031)) = box27970_7_gram18_run0 := by decide +kernel

private theorem box27970_7_gram18_run : box27970_7_gram16_right.bind (run row27970Orientation.signs 11 0x706276b170b160b1b78171b461b461b3b781b451b031) = box27970_7_gram18_run0 :=
  box27970_7_gram18_run0_eq

def box27970_7_gram18 : Tree 12 := .close 11 0x706276b170b160b1b78171b461b461b3b781b451b031
private theorem box27970_7_gram18_checked : box27970_7_gram18.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram16_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram18_run (by decide +kernel)

def box27970_7_gram16 : Tree 12 := .split 5 0x63b9968198b391b361b3 1 11 (28682053803662) box27970_7_gram17 box27970_7_gram18
private theorem box27970_7_gram16_checked : box27970_7_gram16.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram16_run box27970_7_gram16_left_eq box27970_7_gram16_right_eq box27970_7_gram17_checked box27970_7_gram18_checked

private def box27970_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram15_right.bind (run row27970Orientation.signs 15 0x706276b170b160b161b071b4607276b170b1b781619898b391b381b3b031))).map Grid.toRows)
private def box27970_7_gram19_run0 : Option (Grid 12) := box27970_7_gram19_run0Rows.map Grid.ofRows
private theorem box27970_7_gram19_run0_eq : (box27970_7_gram15_right.bind (run row27970Orientation.signs 15 0x706276b170b160b161b071b4607276b170b1b781619898b391b381b3b031)) = box27970_7_gram19_run0 := by decide +kernel

private theorem box27970_7_gram19_run : box27970_7_gram15_right.bind (run row27970Orientation.signs 15 0x706276b170b160b161b071b4607276b170b1b781619898b391b381b3b031) = box27970_7_gram19_run0 :=
  box27970_7_gram19_run0_eq

def box27970_7_gram19 : Tree 12 := .close 15 0x706276b170b160b161b071b4607276b170b1b781619898b391b381b3b031
private theorem box27970_7_gram19_checked : box27970_7_gram19.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram19_run (by decide +kernel)

def box27970_7_gram15 : Tree 12 := .split 8 0x96a5659861b4b08385b180b1b451b031 3 11 (-148744380106103) box27970_7_gram16 box27970_7_gram19
private theorem box27970_7_gram15_checked : box27970_7_gram15.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram15_run box27970_7_gram15_left_eq box27970_7_gram15_right_eq box27970_7_gram16_checked box27970_7_gram19_checked

private def box27970_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram14_right.bind (run row27970Orientation.signs 12 0x71b4b78171b4b78143b875b471b461b484b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram20_run0 : Option (Grid 12) := box27970_7_gram20_run0Rows.map Grid.ofRows
private theorem box27970_7_gram20_run0_eq : (box27970_7_gram14_right.bind (run row27970Orientation.signs 12 0x71b4b78171b4b78143b875b471b461b484b1b781b451b031)) = box27970_7_gram20_run0 := by decide +kernel

private theorem box27970_7_gram20_run : box27970_7_gram14_right.bind (run row27970Orientation.signs 12 0x71b4b78171b4b78143b875b471b461b484b1b781b451b031) = box27970_7_gram20_run0 :=
  box27970_7_gram20_run0_eq

private def box27970_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram20_run0 0 0 3 11 (-148744380106103) false).map Grid.toRows)
private def box27970_7_gram20_left : Option (Grid 12) := box27970_7_gram20_leftRows.map Grid.ofRows
private theorem box27970_7_gram20_left_eq : splitChild? row27970Orientation.signs box27970_7_gram20_run0 0 0 3 11 (-148744380106103) false = box27970_7_gram20_left := by decide +kernel

private def box27970_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram20_run0 0 0 3 11 (-148744380106103) true).map Grid.toRows)
private def box27970_7_gram20_right : Option (Grid 12) := box27970_7_gram20_rightRows.map Grid.ofRows
private theorem box27970_7_gram20_right_eq : splitChild? row27970Orientation.signs box27970_7_gram20_run0 0 0 3 11 (-148744380106103) true = box27970_7_gram20_right := by decide +kernel

private def box27970_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram20_left.bind (run row27970Orientation.signs 32 0xa062a281a8718271213032a6a1b4a874ba93a893a753a253a053607276b15341a1b03270a3b973b843b852b670b4ba7461b360835273a753a05375b184b150b140b1b781a3b963b971b461b4ba74ba938193b083a75375b164b18091b7819681534173b86598619863b471b498b391b343b1b781b031))).map Grid.toRows)
private def box27970_7_gram21_run0 : Option (Grid 12) := box27970_7_gram21_run0Rows.map Grid.ofRows
private theorem box27970_7_gram21_run0_eq : (box27970_7_gram20_left.bind (run row27970Orientation.signs 32 0xa062a281a8718271213032a6a1b4a874ba93a893a753a253a053607276b15341a1b03270a3b973b843b852b670b4ba7461b360835273a753a05375b184b150b140b1b781a3b963b971b461b4ba74ba938193b083a75375b164b18091b7819681534173b86598619863b471b498b391b343b1b781b031)) = box27970_7_gram21_run0 := by decide +kernel

private def box27970_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram21_run0.bind (run row27970Orientation.signs 27 0xa062a281a8718271213032a6a1b4a874ba93a893a753a253a053607276b15341a1b03270a3b973b843b852b670b4ba7461b360835273))).map Grid.toRows)
private def box27970_7_gram21_run32 : Option (Grid 12) := box27970_7_gram21_run32Rows.map Grid.ofRows
private theorem box27970_7_gram21_run32_eq : (box27970_7_gram21_run0.bind (run row27970Orientation.signs 27 0xa062a281a8718271213032a6a1b4a874ba93a893a753a253a053607276b15341a1b03270a3b973b843b852b670b4ba7461b360835273)) = box27970_7_gram21_run32 := by decide +kernel

private theorem box27970_7_gram21_run : box27970_7_gram20_left.bind (run row27970Orientation.signs 59 0xa062a281a8718271213032a6a1b4a874ba93a893a753a253a053607276b15341a1b03270a3b973b843b852b670b4ba7461b360835273a753a05375b184b150b140b1b781a3b963b971b461b4ba74ba938193b083a75375b164b18091b7819681534173b86598619863b471b498b391b343b1b781b031) = box27970_7_gram21_run32 :=
  run_from_eq row27970Orientation.signs 32 27 0xa062a281a8718271213032a6a1b4a874ba93a893a753a253a053607276b15341a1b03270a3b973b843b852b670b4ba7461b360835273a753a05375b184b150b140b1b781a3b963b971b461b4ba74ba938193b083a75375b164b18091b7819681534173b86598619863b471b498b391b343b1b781b031 box27970_7_gram21_run0_eq (box27970_7_gram21_run32_eq)

def box27970_7_gram21 : Tree 12 := .close 59 0xa062a281a8718271213032a6a1b4a874ba93a893a753a253a053607276b15341a1b03270a3b973b843b852b670b4ba7461b360835273a753a05375b184b150b140b1b781a3b963b971b461b4ba74ba938193b083a75375b164b18091b7819681534173b86598619863b471b498b391b343b1b781b031
private theorem box27970_7_gram21_checked : box27970_7_gram21.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram21_run (by decide +kernel)

private def box27970_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram20_right.bind (run row27970Orientation.signs 32 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b973b871b470b4ba7464b1b7813270a74073b8a09571b470b461b3908380b150b140b1b781b03163b981939683b08380b1809143b863b471b498b391b343b1b781))).map Grid.toRows)
private def box27970_7_gram22_run0 : Option (Grid 12) := box27970_7_gram22_run0Rows.map Grid.ofRows
private theorem box27970_7_gram22_run0_eq : (box27970_7_gram20_right.bind (run row27970Orientation.signs 32 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b973b871b470b4ba7464b1b7813270a74073b8a09571b470b461b3908380b150b140b1b781b03163b981939683b08380b1809143b863b471b498b391b343b1b781)) = box27970_7_gram22_run0 := by decide +kernel

private def box27970_7_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram22_run0.bind (run row27970Orientation.signs 32 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b9))).map Grid.toRows)
private def box27970_7_gram22_run32 : Option (Grid 12) := box27970_7_gram22_run32Rows.map Grid.ofRows
private theorem box27970_7_gram22_run32_eq : (box27970_7_gram22_run0.bind (run row27970Orientation.signs 32 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b9)) = box27970_7_gram22_run32 := by decide +kernel

private def box27970_7_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram22_run32.bind (run row27970Orientation.signs 2 0x60b961b4))).map Grid.toRows)
private def box27970_7_gram22_run64 : Option (Grid 12) := box27970_7_gram22_run64Rows.map Grid.ofRows
private theorem box27970_7_gram22_run64_eq : (box27970_7_gram22_run32.bind (run row27970Orientation.signs 2 0x60b961b4)) = box27970_7_gram22_run64 := by decide +kernel

private theorem box27970_7_gram22_run : box27970_7_gram20_right.bind (run row27970Orientation.signs 66 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b973b871b470b4ba7464b1b7813270a74073b8a09571b470b461b3908380b150b140b1b781b03163b981939683b08380b1809143b863b471b498b391b343b1b781) = box27970_7_gram22_run64 :=
  run_from_eq row27970Orientation.signs 32 34 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b973b871b470b4ba7464b1b7813270a74073b8a09571b470b461b3908380b150b140b1b781b03163b981939683b08380b1809143b863b471b498b391b343b1b781 box27970_7_gram22_run0_eq (run_from_eq row27970Orientation.signs 32 2 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b9 box27970_7_gram22_run32_eq (box27970_7_gram22_run64_eq))

private def box27970_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram22_run64 0 0 1 11 (43752958465428) false).map Grid.toRows)
private def box27970_7_gram22_left : Option (Grid 12) := box27970_7_gram22_leftRows.map Grid.ofRows
private theorem box27970_7_gram22_left_eq : splitChild? row27970Orientation.signs box27970_7_gram22_run64 0 0 1 11 (43752958465428) false = box27970_7_gram22_left := by decide +kernel

private def box27970_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram22_run64 0 0 1 11 (43752958465428) true).map Grid.toRows)
private def box27970_7_gram22_right : Option (Grid 12) := box27970_7_gram22_rightRows.map Grid.ofRows
private theorem box27970_7_gram22_right_eq : splitChild? row27970Orientation.signs box27970_7_gram22_run64 0 0 1 11 (43752958465428) true = box27970_7_gram22_right := by decide +kernel

private def box27970_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram22_left.bind (run row27970Orientation.signs 8 0x4063607276b143b170b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram23_run0 : Option (Grid 12) := box27970_7_gram23_run0Rows.map Grid.ofRows
private theorem box27970_7_gram23_run0_eq : (box27970_7_gram22_left.bind (run row27970Orientation.signs 8 0x4063607276b143b170b1b781b451b031)) = box27970_7_gram23_run0 := by decide +kernel

private theorem box27970_7_gram23_run : box27970_7_gram22_left.bind (run row27970Orientation.signs 8 0x4063607276b143b170b1b781b451b031) = box27970_7_gram23_run0 :=
  box27970_7_gram23_run0_eq

def box27970_7_gram23 : Tree 12 := .close 8 0x4063607276b143b170b1b781b451b031
private theorem box27970_7_gram23_checked : box27970_7_gram23.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram22_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram23_run (by decide +kernel)

private def box27970_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram22_right.bind (run row27970Orientation.signs 16 0xb0a9a0b6b0a6ba749083a0536072a062706276b180b170b150b1b781b451b031))).map Grid.toRows)
private def box27970_7_gram24_run0 : Option (Grid 12) := box27970_7_gram24_run0Rows.map Grid.ofRows
private theorem box27970_7_gram24_run0_eq : (box27970_7_gram22_right.bind (run row27970Orientation.signs 16 0xb0a9a0b6b0a6ba749083a0536072a062706276b180b170b150b1b781b451b031)) = box27970_7_gram24_run0 := by decide +kernel

private theorem box27970_7_gram24_run : box27970_7_gram22_right.bind (run row27970Orientation.signs 16 0xb0a9a0b6b0a6ba749083a0536072a062706276b180b170b150b1b781b451b031) = box27970_7_gram24_run0 :=
  box27970_7_gram24_run0_eq

def box27970_7_gram24 : Tree 12 := .close 16 0xb0a9a0b6b0a6ba749083a0536072a062706276b180b170b150b1b781b451b031
private theorem box27970_7_gram24_checked : box27970_7_gram24.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram22_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram24_run (by decide +kernel)

def box27970_7_gram22 : Tree 12 := .split 66 0x60b961b461b364a3607276b196ba63b961b464a3ba93a25396baa3b9ba74a7b3ba93a3b9ba74a7b3ba93a3b9ba74a740a053a3b9ba743270a7405273a05375b152b1a3b973b871b470b4ba7464b1b7813270a74073b8a09571b470b461b3908380b150b140b1b781b03163b981939683b08380b1809143b863b471b498b391b343b1b781 1 11 (43752958465428) box27970_7_gram23 box27970_7_gram24
private theorem box27970_7_gram22_checked : box27970_7_gram22.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram22_run box27970_7_gram22_left_eq box27970_7_gram22_right_eq box27970_7_gram23_checked box27970_7_gram24_checked

def box27970_7_gram20 : Tree 12 := .split 12 0x71b4b78171b4b78143b875b471b461b484b1b781b451b031 3 11 (-148744380106103) box27970_7_gram21 box27970_7_gram22
private theorem box27970_7_gram20_checked : box27970_7_gram20.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram14_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram20_run box27970_7_gram20_left_eq box27970_7_gram20_right_eq box27970_7_gram21_checked box27970_7_gram22_checked

def box27970_7_gram14 : Tree 12 := .split 6 0xb08361b38093918363b998b3 1 11 (36217506134545) box27970_7_gram15 box27970_7_gram20
private theorem box27970_7_gram14_checked : box27970_7_gram14.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram14_run box27970_7_gram14_left_eq box27970_7_gram14_right_eq box27970_7_gram15_checked box27970_7_gram20_checked

private def box27970_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3))).map Grid.toRows)
private def box27970_7_gram25_run0 : Option (Grid 12) := box27970_7_gram25_run0Rows.map Grid.ofRows
private theorem box27970_7_gram25_run0_eq : (box27970_7_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3)) = box27970_7_gram25_run0 := by decide +kernel

private theorem box27970_7_gram25_run : box27970_7_gram13_right.bind (run row27970Orientation.signs 3 0xb083809398b3) = box27970_7_gram25_run0 :=
  box27970_7_gram25_run0_eq

private def box27970_7_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram25_run0 0 0 1 11 (36217506134545) false).map Grid.toRows)
private def box27970_7_gram25_left : Option (Grid 12) := box27970_7_gram25_leftRows.map Grid.ofRows
private theorem box27970_7_gram25_left_eq : splitChild? row27970Orientation.signs box27970_7_gram25_run0 0 0 1 11 (36217506134545) false = box27970_7_gram25_left := by decide +kernel

private def box27970_7_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_7_gram25_run0 0 0 1 11 (36217506134545) true).map Grid.toRows)
private def box27970_7_gram25_right : Option (Grid 12) := box27970_7_gram25_rightRows.map Grid.ofRows
private theorem box27970_7_gram25_right_eq : splitChild? row27970Orientation.signs box27970_7_gram25_run0 0 0 1 11 (36217506134545) true = box27970_7_gram25_right := by decide +kernel

private def box27970_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram25_left.bind (run row27970Orientation.signs 32 0x6083607286b163b180b170b1b781768161b063b971b48193607270b1b7819681768161b091b88193607276b170b1b78171b461b491b361b3b78163b991b896b481b3b451b031))).map Grid.toRows)
private def box27970_7_gram26_run0 : Option (Grid 12) := box27970_7_gram26_run0Rows.map Grid.ofRows
private theorem box27970_7_gram26_run0_eq : (box27970_7_gram25_left.bind (run row27970Orientation.signs 32 0x6083607286b163b180b170b1b781768161b063b971b48193607270b1b7819681768161b091b88193607276b170b1b78171b461b491b361b3b78163b991b896b481b3b451b031)) = box27970_7_gram26_run0 := by decide +kernel

private def box27970_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram26_run0.bind (run row27970Orientation.signs 3 0x6083607286b1))).map Grid.toRows)
private def box27970_7_gram26_run32 : Option (Grid 12) := box27970_7_gram26_run32Rows.map Grid.ofRows
private theorem box27970_7_gram26_run32_eq : (box27970_7_gram26_run0.bind (run row27970Orientation.signs 3 0x6083607286b1)) = box27970_7_gram26_run32 := by decide +kernel

private theorem box27970_7_gram26_run : box27970_7_gram25_left.bind (run row27970Orientation.signs 35 0x6083607286b163b180b170b1b781768161b063b971b48193607270b1b7819681768161b091b88193607276b170b1b78171b461b491b361b3b78163b991b896b481b3b451b031) = box27970_7_gram26_run32 :=
  run_from_eq row27970Orientation.signs 32 3 0x6083607286b163b180b170b1b781768161b063b971b48193607270b1b7819681768161b091b88193607276b170b1b78171b461b491b361b3b78163b991b896b481b3b451b031 box27970_7_gram26_run0_eq (box27970_7_gram26_run32_eq)

def box27970_7_gram26 : Tree 12 := .close 35 0x6083607286b163b180b170b1b781768161b063b971b48193607270b1b7819681768161b091b88193607276b170b1b78171b461b491b361b3b78163b991b896b481b3b451b031
private theorem box27970_7_gram26_checked : box27970_7_gram26.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram25_left = true :=
  Tree.checkToFrom_close_eq box27970_7_gram26_run (by decide +kernel)

private def box27970_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram25_right.bind (run row27970Orientation.signs 32 0x631063b960729681768161b0607276b170b160b1b78161b071b4607276b170b1b78171b461b3b781b03163b996b471b494b3b04343b1b78143b891b871b461b481b384b1b781b451))).map Grid.toRows)
private def box27970_7_gram27_run0 : Option (Grid 12) := box27970_7_gram27_run0Rows.map Grid.ofRows
private theorem box27970_7_gram27_run0_eq : (box27970_7_gram25_right.bind (run row27970Orientation.signs 32 0x631063b960729681768161b0607276b170b160b1b78161b071b4607276b170b1b78171b461b3b781b03163b996b471b494b3b04343b1b78143b891b871b461b481b384b1b781b451)) = box27970_7_gram27_run0 := by decide +kernel

private def box27970_7_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_7_gram27_run0.bind (run row27970Orientation.signs 4 0x631063b960729681))).map Grid.toRows)
private def box27970_7_gram27_run32 : Option (Grid 12) := box27970_7_gram27_run32Rows.map Grid.ofRows
private theorem box27970_7_gram27_run32_eq : (box27970_7_gram27_run0.bind (run row27970Orientation.signs 4 0x631063b960729681)) = box27970_7_gram27_run32 := by decide +kernel

private theorem box27970_7_gram27_run : box27970_7_gram25_right.bind (run row27970Orientation.signs 36 0x631063b960729681768161b0607276b170b160b1b78161b071b4607276b170b1b78171b461b3b781b03163b996b471b494b3b04343b1b78143b891b871b461b481b384b1b781b451) = box27970_7_gram27_run32 :=
  run_from_eq row27970Orientation.signs 32 4 0x631063b960729681768161b0607276b170b160b1b78161b071b4607276b170b1b78171b461b3b781b03163b996b471b494b3b04343b1b78143b891b871b461b481b384b1b781b451 box27970_7_gram27_run0_eq (box27970_7_gram27_run32_eq)

def box27970_7_gram27 : Tree 12 := .close 36 0x631063b960729681768161b0607276b170b160b1b78161b071b4607276b170b1b78171b461b3b781b03163b996b471b494b3b04343b1b78143b891b871b461b481b384b1b781b451
private theorem box27970_7_gram27_checked : box27970_7_gram27.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram25_right = true :=
  Tree.checkToFrom_close_eq box27970_7_gram27_run (by decide +kernel)

def box27970_7_gram25 : Tree 12 := .split 3 0xb083809398b3 1 11 (36217506134545) box27970_7_gram26 box27970_7_gram27
private theorem box27970_7_gram25_checked : box27970_7_gram25.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box27970_7_gram25_run box27970_7_gram25_left_eq box27970_7_gram25_right_eq box27970_7_gram26_checked box27970_7_gram27_checked

def box27970_7_gram13 : Tree 12 := .split 0 0x0 3 11 (-137144582048528) box27970_7_gram14 box27970_7_gram25
theorem box27970_7_gram13_checked : box27970_7_gram13.checkToFrom row27970Orientation.signs (fun _ => false) box27970_7_gram12_left = true :=
  Tree.checkToFrom_split_eq box27970_7_gram13_run box27970_7_gram13_left_eq box27970_7_gram13_right_eq box27970_7_gram14_checked box27970_7_gram25_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
