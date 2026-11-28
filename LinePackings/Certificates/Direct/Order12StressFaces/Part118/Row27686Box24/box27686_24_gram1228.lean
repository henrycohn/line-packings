module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1227_left.bind (run row27686Orientation.signs 7 0x978398309273807387a132707031))).map Grid.toRows)
private def box27686_24_gram1228_run0 : Option (Grid 12) := box27686_24_gram1228_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1228_run0_eq : (box27686_24_gram1227_left.bind (run row27686Orientation.signs 7 0x978398309273807387a132707031)) = box27686_24_gram1228_run0 := by decide +kernel

private theorem box27686_24_gram1228_run : box27686_24_gram1227_left.bind (run row27686Orientation.signs 7 0x978398309273807387a132707031) = box27686_24_gram1228_run0 :=
  box27686_24_gram1228_run0_eq

private def box27686_24_gram1228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1228_run0 0 0 1 7 (-37951765890128) false).map Grid.toRows)
private def box27686_24_gram1228_left : Option (Grid 12) := box27686_24_gram1228_leftRows.map Grid.ofRows
private theorem box27686_24_gram1228_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1228_run0 0 0 1 7 (-37951765890128) false = box27686_24_gram1228_left := by decide +kernel

private def box27686_24_gram1228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1228_run0 0 0 1 7 (-37951765890128) true).map Grid.toRows)
private def box27686_24_gram1228_right : Option (Grid 12) := box27686_24_gram1228_rightRows.map Grid.ofRows
private theorem box27686_24_gram1228_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1228_run0 0 0 1 7 (-37951765890128) true = box27686_24_gram1228_right := by decide +kernel

private def box27686_24_gram1229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1228_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984081938173807387a14081847187319031849091748193978391838173807387a140819174819397838173984387a184a1437184a0849084a743a7917491738173a073a471a3717031))).map Grid.toRows)
private def box27686_24_gram1229_run0 : Option (Grid 12) := box27686_24_gram1229_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1229_run0_eq : (box27686_24_gram1228_left.bind (run row27686Orientation.signs 32 0x8174817387a18490984081938173807387a14081847187319031849091748193978391838173807387a140819174819397838173984387a184a1437184a0849084a743a7917491738173a073a471a3717031)) = box27686_24_gram1229_run0 := by decide +kernel

private def box27686_24_gram1229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1229_run0.bind (run row27686Orientation.signs 9 0x8174817387a18490984081938173807387a1))).map Grid.toRows)
private def box27686_24_gram1229_run32 : Option (Grid 12) := box27686_24_gram1229_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1229_run32_eq : (box27686_24_gram1229_run0.bind (run row27686Orientation.signs 9 0x8174817387a18490984081938173807387a1)) = box27686_24_gram1229_run32 := by decide +kernel

private theorem box27686_24_gram1229_run : box27686_24_gram1228_left.bind (run row27686Orientation.signs 41 0x8174817387a18490984081938173807387a14081847187319031849091748193978391838173807387a140819174819397838173984387a184a1437184a0849084a743a7917491738173a073a471a3717031) = box27686_24_gram1229_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x8174817387a18490984081938173807387a14081847187319031849091748193978391838173807387a140819174819397838173984387a184a1437184a0849084a743a7917491738173a073a471a3717031 box27686_24_gram1229_run0_eq (box27686_24_gram1229_run32_eq)

def box27686_24_gram1229 : Tree 12 := .close 41 0x8174817387a18490984081938173807387a14081847187319031849091748193978391838173807387a140819174819397838173984387a184a1437184a0849084a743a7917491738173a073a471a3717031
private theorem box27686_24_gram1229_checked : box27686_24_gram1229.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1228_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1229_run (by decide +kernel)

private def box27686_24_gram1230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1228_right.bind (run row27686Orientation.signs 8 0x6372327076539143637275a143717031))).map Grid.toRows)
private def box27686_24_gram1230_run0 : Option (Grid 12) := box27686_24_gram1230_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1230_run0_eq : (box27686_24_gram1228_right.bind (run row27686Orientation.signs 8 0x6372327076539143637275a143717031)) = box27686_24_gram1230_run0 := by decide +kernel

private theorem box27686_24_gram1230_run : box27686_24_gram1228_right.bind (run row27686Orientation.signs 8 0x6372327076539143637275a143717031) = box27686_24_gram1230_run0 :=
  box27686_24_gram1230_run0_eq

private def box27686_24_gram1230_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1230_run0 0 0 1 10 (60678974701466) false).map Grid.toRows)
private def box27686_24_gram1230_left : Option (Grid 12) := box27686_24_gram1230_leftRows.map Grid.ofRows
private theorem box27686_24_gram1230_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1230_run0 0 0 1 10 (60678974701466) false = box27686_24_gram1230_left := by decide +kernel

private def box27686_24_gram1230_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1230_run0 0 0 1 10 (60678974701466) true).map Grid.toRows)
private def box27686_24_gram1230_right : Option (Grid 12) := box27686_24_gram1230_rightRows.map Grid.ofRows
private theorem box27686_24_gram1230_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1230_run0 0 0 1 10 (60678974701466) true = box27686_24_gram1230_right := by decide +kernel

private def box27686_24_gram1231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1230_left.bind (run row27686Orientation.signs 21 0xb1757653b781b193b783b183918387a15471637153719830b3a8617584738173807387a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram1231_run0 : Option (Grid 12) := box27686_24_gram1231_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1231_run0_eq : (box27686_24_gram1230_left.bind (run row27686Orientation.signs 21 0xb1757653b781b193b783b183918387a15471637153719830b3a8617584738173807387a175a1a471a371)) = box27686_24_gram1231_run0 := by decide +kernel

private theorem box27686_24_gram1231_run : box27686_24_gram1230_left.bind (run row27686Orientation.signs 21 0xb1757653b781b193b783b183918387a15471637153719830b3a8617584738173807387a175a1a471a371) = box27686_24_gram1231_run0 :=
  box27686_24_gram1231_run0_eq

private def box27686_24_gram1231_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1231_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1231_left : Option (Grid 12) := box27686_24_gram1231_leftRows.map Grid.ofRows
private theorem box27686_24_gram1231_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1231_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1231_left := by decide +kernel

private def box27686_24_gram1231_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1231_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1231_right : Option (Grid 12) := box27686_24_gram1231_rightRows.map Grid.ofRows
private theorem box27686_24_gram1231_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1231_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1231_right := by decide +kernel

private def box27686_24_gram1232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1231_left.bind (run row27686Orientation.signs 26 0x96b8849063708640608764a5a65376324081983184906370608797839183763287a184a1637081738073763232706072a3717031))).map Grid.toRows)
private def box27686_24_gram1232_run0 : Option (Grid 12) := box27686_24_gram1232_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1232_run0_eq : (box27686_24_gram1231_left.bind (run row27686Orientation.signs 26 0x96b8849063708640608764a5a65376324081983184906370608797839183763287a184a1637081738073763232706072a3717031)) = box27686_24_gram1232_run0 := by decide +kernel

private theorem box27686_24_gram1232_run : box27686_24_gram1231_left.bind (run row27686Orientation.signs 26 0x96b8849063708640608764a5a65376324081983184906370608797839183763287a184a1637081738073763232706072a3717031) = box27686_24_gram1232_run0 :=
  box27686_24_gram1232_run0_eq

private def box27686_24_gram1232_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1232_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1232_left : Option (Grid 12) := box27686_24_gram1232_leftRows.map Grid.ofRows
private theorem box27686_24_gram1232_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1232_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1232_left := by decide +kernel

private def box27686_24_gram1232_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1232_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1232_right : Option (Grid 12) := box27686_24_gram1232_rightRows.map Grid.ofRows
private theorem box27686_24_gram1232_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1232_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1232_right := by decide +kernel

private def box27686_24_gram1233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1232_left.bind (run row27686Orientation.signs 32 0x409898b69653984340818471637153714371954163709640864043a764a5617560849174918381738073a65364536072763287a175a184a1a4715471a371637153717031))).map Grid.toRows)
private def box27686_24_gram1233_run0 : Option (Grid 12) := box27686_24_gram1233_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1233_run0_eq : (box27686_24_gram1232_left.bind (run row27686Orientation.signs 32 0x409898b69653984340818471637153714371954163709640864043a764a5617560849174918381738073a65364536072763287a175a184a1a4715471a371637153717031)) = box27686_24_gram1233_run0 := by decide +kernel

private def box27686_24_gram1233_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1233_run0.bind (run row27686Orientation.signs 2 0x409898b6))).map Grid.toRows)
private def box27686_24_gram1233_run32 : Option (Grid 12) := box27686_24_gram1233_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1233_run32_eq : (box27686_24_gram1233_run0.bind (run row27686Orientation.signs 2 0x409898b6)) = box27686_24_gram1233_run32 := by decide +kernel

private theorem box27686_24_gram1233_run : box27686_24_gram1232_left.bind (run row27686Orientation.signs 34 0x409898b69653984340818471637153714371954163709640864043a764a5617560849174918381738073a65364536072763287a175a184a1a4715471a371637153717031) = box27686_24_gram1233_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x409898b69653984340818471637153714371954163709640864043a764a5617560849174918381738073a65364536072763287a175a184a1a4715471a371637153717031 box27686_24_gram1233_run0_eq (box27686_24_gram1233_run32_eq)

def box27686_24_gram1233 : Tree 12 := .close 34 0x409898b69653984340818471637153714371954163709640864043a764a5617560849174918381738073a65364536072763287a175a184a1a4715471a371637153717031
private theorem box27686_24_gram1233_checked : box27686_24_gram1233.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1232_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1233_run (by decide +kernel)

private def box27686_24_gram1234_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1232_right.bind (run row27686Orientation.signs 32 0x40988497908798b697838673763287a184a198316370964096b863a8608764a5a68581738073a653763287a185a164906370327096408640608764a5a675857381738073a6536072763287a175a184a1a4715471a3716371537140717031))).map Grid.toRows)
private def box27686_24_gram1234_run0 : Option (Grid 12) := box27686_24_gram1234_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1234_run0_eq : (box27686_24_gram1232_right.bind (run row27686Orientation.signs 32 0x40988497908798b697838673763287a184a198316370964096b863a8608764a5a68581738073a653763287a185a164906370327096408640608764a5a675857381738073a6536072763287a175a184a1a4715471a3716371537140717031)) = box27686_24_gram1234_run0 := by decide +kernel

private def box27686_24_gram1234_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1234_run0.bind (run row27686Orientation.signs 15 0x40988497908798b697838673763287a184a198316370964096b863a86087))).map Grid.toRows)
private def box27686_24_gram1234_run32 : Option (Grid 12) := box27686_24_gram1234_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1234_run32_eq : (box27686_24_gram1234_run0.bind (run row27686Orientation.signs 15 0x40988497908798b697838673763287a184a198316370964096b863a86087)) = box27686_24_gram1234_run32 := by decide +kernel

private theorem box27686_24_gram1234_run : box27686_24_gram1232_right.bind (run row27686Orientation.signs 47 0x40988497908798b697838673763287a184a198316370964096b863a8608764a5a68581738073a653763287a185a164906370327096408640608764a5a675857381738073a6536072763287a175a184a1a4715471a3716371537140717031) = box27686_24_gram1234_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x40988497908798b697838673763287a184a198316370964096b863a8608764a5a68581738073a653763287a185a164906370327096408640608764a5a675857381738073a6536072763287a175a184a1a4715471a3716371537140717031 box27686_24_gram1234_run0_eq (box27686_24_gram1234_run32_eq)

def box27686_24_gram1234 : Tree 12 := .close 47 0x40988497908798b697838673763287a184a198316370964096b863a8608764a5a68581738073a653763287a185a164906370327096408640608764a5a675857381738073a6536072763287a175a184a1a4715471a3716371537140717031
private theorem box27686_24_gram1234_checked : box27686_24_gram1234.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1232_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1234_run (by decide +kernel)

def box27686_24_gram1232 : Tree 12 := .split 26 0x96b8849063708640608764a5a65376324081983184906370608797839183763287a184a1637081738073763232706072a3717031 1 7 (-32269963687293) box27686_24_gram1233 box27686_24_gram1234
private theorem box27686_24_gram1232_checked : box27686_24_gram1232.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1231_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1232_run box27686_24_gram1232_left_eq box27686_24_gram1232_right_eq box27686_24_gram1233_checked box27686_24_gram1234_checked

private def box27686_24_gram1235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1231_right.bind (run row27686Orientation.signs 32 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a97497839183857382735273817321738073b062763287a184a1b781a081a2719831903163703270b193a9839183b08381732173a07380736072a371637153717031))).map Grid.toRows)
private def box27686_24_gram1235_run0 : Option (Grid 12) := box27686_24_gram1235_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1235_run0_eq : (box27686_24_gram1231_right.bind (run row27686Orientation.signs 32 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a97497839183857382735273817321738073b062763287a184a1b781a081a2719831903163703270b193a9839183b08381732173a07380736072a371637153717031)) = box27686_24_gram1235_run0 := by decide +kernel

private def box27686_24_gram1235_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1235_run0.bind (run row27686Orientation.signs 32 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a974))).map Grid.toRows)
private def box27686_24_gram1235_run32 : Option (Grid 12) := box27686_24_gram1235_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1235_run32_eq : (box27686_24_gram1235_run0.bind (run row27686Orientation.signs 32 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a974)) = box27686_24_gram1235_run32 := by decide +kernel

private def box27686_24_gram1235_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1235_run32.bind (run row27686Orientation.signs 23 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b7819031))).map Grid.toRows)
private def box27686_24_gram1235_run64 : Option (Grid 12) := box27686_24_gram1235_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1235_run64_eq : (box27686_24_gram1235_run32.bind (run row27686Orientation.signs 23 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b7819031)) = box27686_24_gram1235_run64 := by decide +kernel

private theorem box27686_24_gram1235_run : box27686_24_gram1231_right.bind (run row27686Orientation.signs 87 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a97497839183857382735273817321738073b062763287a184a1b781a081a2719831903163703270b193a9839183b08381732173a07380736072a371637153717031) = box27686_24_gram1235_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a97497839183857382735273817321738073b062763287a184a1b781a081a2719831903163703270b193a9839183b08381732173a07380736072a371637153717031 box27686_24_gram1235_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a974 box27686_24_gram1235_run32_eq (box27686_24_gram1235_run64_eq))

def box27686_24_gram1235 : Tree 12 := .close 87 0x918398b0b062b28160b8b297b19782b6b062b78192a0b780b180864060b8b297608764a5a653b0627632b781903192a08490b18063708640b098b297b197608764a5a68597838073a6539253763287a185a184a1b7814081a2719541983192a08490b1806370b098b1976087a97497839183857382735273817321738073b062763287a184a1b781a081a2719831903163703270b193a9839183b08381732173a07380736072a371637153717031
private theorem box27686_24_gram1235_checked : box27686_24_gram1235.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1231_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1235_run (by decide +kernel)

def box27686_24_gram1231 : Tree 12 := .split 21 0xb1757653b781b193b783b183918387a15471637153719830b3a8617584738173807387a175a1a471a371 3 7 (96102164705950) box27686_24_gram1232 box27686_24_gram1235
private theorem box27686_24_gram1231_checked : box27686_24_gram1231.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1230_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1231_run box27686_24_gram1231_left_eq box27686_24_gram1231_right_eq box27686_24_gram1232_checked box27686_24_gram1235_checked

private def box27686_24_gram1236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1230_right.bind (run row27686Orientation.signs 2 0x617575a1))).map Grid.toRows)
private def box27686_24_gram1236_run0 : Option (Grid 12) := box27686_24_gram1236_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1236_run0_eq : (box27686_24_gram1230_right.bind (run row27686Orientation.signs 2 0x617575a1)) = box27686_24_gram1236_run0 := by decide +kernel

private theorem box27686_24_gram1236_run : box27686_24_gram1230_right.bind (run row27686Orientation.signs 2 0x617575a1) = box27686_24_gram1236_run0 :=
  box27686_24_gram1236_run0_eq

private def box27686_24_gram1236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1236_run0 0 0 3 7 (96102164705950) false).map Grid.toRows)
private def box27686_24_gram1236_left : Option (Grid 12) := box27686_24_gram1236_leftRows.map Grid.ofRows
private theorem box27686_24_gram1236_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1236_run0 0 0 3 7 (96102164705950) false = box27686_24_gram1236_left := by decide +kernel

private def box27686_24_gram1236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1236_run0 0 0 3 7 (96102164705950) true).map Grid.toRows)
private def box27686_24_gram1236_right : Option (Grid 12) := box27686_24_gram1236_rightRows.map Grid.ofRows
private theorem box27686_24_gram1236_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1236_run0 0 0 3 7 (96102164705950) true = box27686_24_gram1236_right := by decide +kernel

private def box27686_24_gram1237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1236_left.bind (run row27686Orientation.signs 14 0x6370817387a18173765387a163703270817376536372607253717031))).map Grid.toRows)
private def box27686_24_gram1237_run0 : Option (Grid 12) := box27686_24_gram1237_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1237_run0_eq : (box27686_24_gram1236_left.bind (run row27686Orientation.signs 14 0x6370817387a18173765387a163703270817376536372607253717031)) = box27686_24_gram1237_run0 := by decide +kernel

private theorem box27686_24_gram1237_run : box27686_24_gram1236_left.bind (run row27686Orientation.signs 14 0x6370817387a18173765387a163703270817376536372607253717031) = box27686_24_gram1237_run0 :=
  box27686_24_gram1237_run0_eq

private def box27686_24_gram1237_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1237_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1237_left : Option (Grid 12) := box27686_24_gram1237_leftRows.map Grid.ofRows
private theorem box27686_24_gram1237_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1237_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1237_left := by decide +kernel

private def box27686_24_gram1237_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1237_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1237_right : Option (Grid 12) := box27686_24_gram1237_rightRows.map Grid.ofRows
private theorem box27686_24_gram1237_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1237_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1237_right := by decide +kernel

private def box27686_24_gram1238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1237_left.bind (run row27686Orientation.signs 32 0x98b6967586739843763284719541637063b996b8b398917497839183867381739843763287a184a1547163714371849063703270983043a761758173807387a175a1a471a3717031))).map Grid.toRows)
private def box27686_24_gram1238_run0 : Option (Grid 12) := box27686_24_gram1238_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1238_run0_eq : (box27686_24_gram1237_left.bind (run row27686Orientation.signs 32 0x98b6967586739843763284719541637063b996b8b398917497839183867381739843763287a184a1547163714371849063703270983043a761758173807387a175a1a471a3717031)) = box27686_24_gram1238_run0 := by decide +kernel

private def box27686_24_gram1238_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1238_run0.bind (run row27686Orientation.signs 4 0x98b6967586739843))).map Grid.toRows)
private def box27686_24_gram1238_run32 : Option (Grid 12) := box27686_24_gram1238_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1238_run32_eq : (box27686_24_gram1238_run0.bind (run row27686Orientation.signs 4 0x98b6967586739843)) = box27686_24_gram1238_run32 := by decide +kernel

private theorem box27686_24_gram1238_run : box27686_24_gram1237_left.bind (run row27686Orientation.signs 36 0x98b6967586739843763284719541637063b996b8b398917497839183867381739843763287a184a1547163714371849063703270983043a761758173807387a175a1a471a3717031) = box27686_24_gram1238_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x98b6967586739843763284719541637063b996b8b398917497839183867381739843763287a184a1547163714371849063703270983043a761758173807387a175a1a471a3717031 box27686_24_gram1238_run0_eq (box27686_24_gram1238_run32_eq)

def box27686_24_gram1238 : Tree 12 := .close 36 0x98b6967586739843763284719541637063b996b8b398917497839183867381739843763287a184a1547163714371849063703270983043a761758173807387a175a1a471a3717031
private theorem box27686_24_gram1238_checked : box27686_24_gram1238.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1237_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1238_run (by decide +kernel)

private def box27686_24_gram1239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1237_right.bind (run row27686Orientation.signs 32 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a6858673857352738173a6539143763287a185a1857154716371537163703270b3a843a76175a98381732173a07380736072763287a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_24_gram1239_run0 : Option (Grid 12) := box27686_24_gram1239_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1239_run0_eq : (box27686_24_gram1237_right.bind (run row27686Orientation.signs 32 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a6858673857352738173a6539143763287a185a1857154716371537163703270b3a843a76175a98381732173a07380736072763287a175a1a471a371637143717031)) = box27686_24_gram1239_run0 := by decide +kernel

private def box27686_24_gram1239_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1239_run0.bind (run row27686Orientation.signs 32 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a685))).map Grid.toRows)
private def box27686_24_gram1239_run32 : Option (Grid 12) := box27686_24_gram1239_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1239_run32_eq : (box27686_24_gram1239_run0.bind (run row27686Orientation.signs 32 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a685)) = box27686_24_gram1239_run32 := by decide +kernel

private def box27686_24_gram1239_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1239_run32.bind (run row27686Orientation.signs 8 0x92b8b29898b682b6b285967582659783))).map Grid.toRows)
private def box27686_24_gram1239_run64 : Option (Grid 12) := box27686_24_gram1239_run64Rows.map Grid.ofRows
private theorem box27686_24_gram1239_run64_eq : (box27686_24_gram1239_run32.bind (run row27686Orientation.signs 8 0x92b8b29898b682b6b285967582659783)) = box27686_24_gram1239_run64 := by decide +kernel

private theorem box27686_24_gram1239_run : box27686_24_gram1237_right.bind (run row27686Orientation.signs 72 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a6858673857352738173a6539143763287a185a1857154716371537163703270b3a843a76175a98381732173a07380736072763287a175a1a471a371637143717031) = box27686_24_gram1239_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a6858673857352738173a6539143763287a185a1857154716371537163703270b3a843a76175a98381732173a07380736072763287a175a1a471a371637143717031 box27686_24_gram1239_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a685 box27686_24_gram1239_run32_eq (box27686_24_gram1239_run64_eq))

def box27686_24_gram1239 : Tree 12 := .close 72 0x92b8b29898b682b6b28596758265978386738273b25392536352763287a1983192a096b863a8b5865286a685a97497838673857382738173a653763287a185a1a271954198316370983063a86087a6858673857352738173a6539143763287a185a1857154716371537163703270b3a843a76175a98381732173a07380736072763287a175a1a471a371637143717031
private theorem box27686_24_gram1239_checked : box27686_24_gram1239.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1237_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1239_run (by decide +kernel)

def box27686_24_gram1237 : Tree 12 := .split 14 0x6370817387a18173765387a163703270817376536372607253717031 1 7 (-32269963687293) box27686_24_gram1238 box27686_24_gram1239
private theorem box27686_24_gram1237_checked : box27686_24_gram1237.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1236_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1237_run box27686_24_gram1237_left_eq box27686_24_gram1237_right_eq box27686_24_gram1238_checked box27686_24_gram1239_checked

private def box27686_24_gram1240_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1236_right.bind (run row27686Orientation.signs 24 0x63708490763284a1983163709183817321738073765387a1403163703270983081738073765360726371537143717031))).map Grid.toRows)
private def box27686_24_gram1240_run0 : Option (Grid 12) := box27686_24_gram1240_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1240_run0_eq : (box27686_24_gram1236_right.bind (run row27686Orientation.signs 24 0x63708490763284a1983163709183817321738073765387a1403163703270983081738073765360726371537143717031)) = box27686_24_gram1240_run0 := by decide +kernel

private theorem box27686_24_gram1240_run : box27686_24_gram1236_right.bind (run row27686Orientation.signs 24 0x63708490763284a1983163709183817321738073765387a1403163703270983081738073765360726371537143717031) = box27686_24_gram1240_run0 :=
  box27686_24_gram1240_run0_eq

private def box27686_24_gram1240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1240_run0 0 0 1 7 (-32269963687293) false).map Grid.toRows)
private def box27686_24_gram1240_left : Option (Grid 12) := box27686_24_gram1240_leftRows.map Grid.ofRows
private theorem box27686_24_gram1240_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1240_run0 0 0 1 7 (-32269963687293) false = box27686_24_gram1240_left := by decide +kernel

private def box27686_24_gram1240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1240_run0 0 0 1 7 (-32269963687293) true).map Grid.toRows)
private def box27686_24_gram1240_right : Option (Grid 12) := box27686_24_gram1240_rightRows.map Grid.ofRows
private theorem box27686_24_gram1240_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1240_run0 0 0 1 7 (-32269963687293) true = box27686_24_gram1240_right := by decide +kernel

private def box27686_24_gram1241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1240_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a5967560848493978386738073a653645398439672763287a184a154716371437195419731403192a06370327043a7a67561756084a9749174a983978391838173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_24_gram1241_run0 : Option (Grid 12) := box27686_24_gram1241_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1241_run0_eq : (box27686_24_gram1240_left.bind (run row27686Orientation.signs 32 0x6490648086b996b864a5967560848493978386738073a653645398439672763287a184a154716371437195419731403192a06370327043a7a67561756084a9749174a983978391838173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_24_gram1241_run0 := by decide +kernel

private def box27686_24_gram1241_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1241_run0.bind (run row27686Orientation.signs 23 0x6490648086b996b864a5967560848493978386738073a653645398439672763287a184a154716371437195419731))).map Grid.toRows)
private def box27686_24_gram1241_run32 : Option (Grid 12) := box27686_24_gram1241_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1241_run32_eq : (box27686_24_gram1241_run0.bind (run row27686Orientation.signs 23 0x6490648086b996b864a5967560848493978386738073a653645398439672763287a184a154716371437195419731)) = box27686_24_gram1241_run32 := by decide +kernel

private theorem box27686_24_gram1241_run : box27686_24_gram1240_left.bind (run row27686Orientation.signs 55 0x6490648086b996b864a5967560848493978386738073a653645398439672763287a184a154716371437195419731403192a06370327043a7a67561756084a9749174a983978391838173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031) = box27686_24_gram1241_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x6490648086b996b864a5967560848493978386738073a653645398439672763287a184a154716371437195419731403192a06370327043a7a67561756084a9749174a983978391838173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031 box27686_24_gram1241_run0_eq (box27686_24_gram1241_run32_eq)

def box27686_24_gram1241 : Tree 12 := .close 55 0x6490648086b996b864a5967560848493978386738073a653645398439672763287a184a154716371437195419731403192a06370327043a7a67561756084a9749174a983978391838173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_24_gram1241_checked : box27686_24_gram1241.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1240_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1241_run (by decide +kernel)

private def box27686_24_gram1242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1240_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68673763287a196719831762196b863a86175978386738173a65387a198317621637063a8608761758673817361732173a653763287a16371537163703270a6756175817391436072763287a175a1a371637143717031))).map Grid.toRows)
private def box27686_24_gram1242_run0 : Option (Grid 12) := box27686_24_gram1242_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1242_run0_eq : (box27686_24_gram1240_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b68673763287a196719831762196b863a86175978386738173a65387a198317621637063a8608761758673817361732173a653763287a16371537163703270a6756175817391436072763287a175a1a371637143717031)) = box27686_24_gram1242_run0 := by decide +kernel

private def box27686_24_gram1242_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1242_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b68673763287a196719831762196b863a8617597838673))).map Grid.toRows)
private def box27686_24_gram1242_run32 : Option (Grid 12) := box27686_24_gram1242_run32Rows.map Grid.ofRows
private theorem box27686_24_gram1242_run32_eq : (box27686_24_gram1242_run0.bind (run row27686Orientation.signs 15 0x63b996b8b39898b68673763287a196719831762196b863a8617597838673)) = box27686_24_gram1242_run32 := by decide +kernel

private theorem box27686_24_gram1242_run : box27686_24_gram1240_right.bind (run row27686Orientation.signs 47 0x63b996b8b39898b68673763287a196719831762196b863a86175978386738173a65387a198317621637063a8608761758673817361732173a653763287a16371537163703270a6756175817391436072763287a175a1a371637143717031) = box27686_24_gram1242_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x63b996b8b39898b68673763287a196719831762196b863a86175978386738173a65387a198317621637063a8608761758673817361732173a653763287a16371537163703270a6756175817391436072763287a175a1a371637143717031 box27686_24_gram1242_run0_eq (box27686_24_gram1242_run32_eq)

def box27686_24_gram1242 : Tree 12 := .close 47 0x63b996b8b39898b68673763287a196719831762196b863a86175978386738173a65387a198317621637063a8608761758673817361732173a653763287a16371537163703270a6756175817391436072763287a175a1a371637143717031
private theorem box27686_24_gram1242_checked : box27686_24_gram1242.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1240_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1242_run (by decide +kernel)

def box27686_24_gram1240 : Tree 12 := .split 24 0x63708490763284a1983163709183817321738073765387a1403163703270983081738073765360726371537143717031 1 7 (-32269963687293) box27686_24_gram1241 box27686_24_gram1242
private theorem box27686_24_gram1240_checked : box27686_24_gram1240.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1236_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1240_run box27686_24_gram1240_left_eq box27686_24_gram1240_right_eq box27686_24_gram1241_checked box27686_24_gram1242_checked

def box27686_24_gram1236 : Tree 12 := .split 2 0x617575a1 3 7 (96102164705950) box27686_24_gram1237 box27686_24_gram1240
private theorem box27686_24_gram1236_checked : box27686_24_gram1236.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1230_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1236_run box27686_24_gram1236_left_eq box27686_24_gram1236_right_eq box27686_24_gram1237_checked box27686_24_gram1240_checked

def box27686_24_gram1230 : Tree 12 := .split 8 0x6372327076539143637275a143717031 1 10 (60678974701466) box27686_24_gram1231 box27686_24_gram1236
private theorem box27686_24_gram1230_checked : box27686_24_gram1230.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1228_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1230_run box27686_24_gram1230_left_eq box27686_24_gram1230_right_eq box27686_24_gram1231_checked box27686_24_gram1236_checked

def box27686_24_gram1228 : Tree 12 := .split 7 0x978398309273807387a132707031 1 7 (-37951765890128) box27686_24_gram1229 box27686_24_gram1230
theorem box27686_24_gram1228_checked : box27686_24_gram1228.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1227_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1228_run box27686_24_gram1228_left_eq box27686_24_gram1228_right_eq box27686_24_gram1229_checked box27686_24_gram1230_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
