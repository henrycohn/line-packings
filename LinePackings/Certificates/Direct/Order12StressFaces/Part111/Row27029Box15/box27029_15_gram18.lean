module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box15.Bounds

/-! # Gram checks for row 27029 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram17_left.bind (run row27029Orientation.signs 6 0x5410b251b051502121b5b781))).map Grid.toRows)
private def box27029_15_gram18_run0 : Option (Grid 12) := box27029_15_gram18_run0Rows.map Grid.ofRows
private theorem box27029_15_gram18_run0_eq : (box27029_15_gram17_left.bind (run row27029Orientation.signs 6 0x5410b251b051502121b5b781)) = box27029_15_gram18_run0 := by decide +kernel

private theorem box27029_15_gram18_run : box27029_15_gram17_left.bind (run row27029Orientation.signs 6 0x5410b251b051502121b5b781) = box27029_15_gram18_run0 :=
  box27029_15_gram18_run0_eq

private def box27029_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram18_run0 0 0 3 11 (-62516761348956) false).map Grid.toRows)
private def box27029_15_gram18_left : Option (Grid 12) := box27029_15_gram18_leftRows.map Grid.ofRows
private theorem box27029_15_gram18_left_eq : splitChild? row27029Orientation.signs box27029_15_gram18_run0 0 0 3 11 (-62516761348956) false = box27029_15_gram18_left := by decide +kernel

private def box27029_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram18_run0 0 0 3 11 (-62516761348956) true).map Grid.toRows)
private def box27029_15_gram18_right : Option (Grid 12) := box27029_15_gram18_rightRows.map Grid.ofRows
private theorem box27029_15_gram18_right_eq : splitChild? row27029Orientation.signs box27029_15_gram18_run0 0 0 3 11 (-62516761348956) true = box27029_15_gram18_right := by decide +kernel

private theorem box27029_15_gram19_run : box27029_15_gram18_left.bind (run row27029Orientation.signs 0 0x0) = box27029_15_gram18_left :=
  run_from_zero row27029Orientation.signs 0 box27029_15_gram18_left

private def box27029_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram18_left 0 0 1 11 (69419402399062) false).map Grid.toRows)
private def box27029_15_gram19_left : Option (Grid 12) := box27029_15_gram19_leftRows.map Grid.ofRows
private theorem box27029_15_gram19_left_eq : splitChild? row27029Orientation.signs box27029_15_gram18_left 0 0 1 11 (69419402399062) false = box27029_15_gram19_left := by decide +kernel

private def box27029_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram18_left 0 0 1 11 (69419402399062) true).map Grid.toRows)
private def box27029_15_gram19_right : Option (Grid 12) := box27029_15_gram19_rightRows.map Grid.ofRows
private theorem box27029_15_gram19_right_eq : splitChild? row27029Orientation.signs box27029_15_gram18_left 0 0 1 11 (69419402399062) true = box27029_15_gram19_right := by decide +kernel

private def box27029_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram19_left.bind (run row27029Orientation.signs 7 0xb751b73173b871b573b1b781b751))).map Grid.toRows)
private def box27029_15_gram20_run0 : Option (Grid 12) := box27029_15_gram20_run0Rows.map Grid.ofRows
private theorem box27029_15_gram20_run0_eq : (box27029_15_gram19_left.bind (run row27029Orientation.signs 7 0xb751b73173b871b573b1b781b751)) = box27029_15_gram20_run0 := by decide +kernel

private theorem box27029_15_gram20_run : box27029_15_gram19_left.bind (run row27029Orientation.signs 7 0xb751b73173b871b573b1b781b751) = box27029_15_gram20_run0 :=
  box27029_15_gram20_run0_eq

def box27029_15_gram20 : Tree 12 := .close 7 0xb751b73173b871b573b1b781b751
private theorem box27029_15_gram20_checked : box27029_15_gram20.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram20_run (by decide +kernel)

private def box27029_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram19_right.bind (run row27029Orientation.signs 2 0xb751b451))).map Grid.toRows)
private def box27029_15_gram21_run0 : Option (Grid 12) := box27029_15_gram21_run0Rows.map Grid.ofRows
private theorem box27029_15_gram21_run0_eq : (box27029_15_gram19_right.bind (run row27029Orientation.signs 2 0xb751b451)) = box27029_15_gram21_run0 := by decide +kernel

private theorem box27029_15_gram21_run : box27029_15_gram19_right.bind (run row27029Orientation.signs 2 0xb751b451) = box27029_15_gram21_run0 :=
  box27029_15_gram21_run0_eq

private def box27029_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram21_run0 0 0 3 11 (-78836956046633) false).map Grid.toRows)
private def box27029_15_gram21_left : Option (Grid 12) := box27029_15_gram21_leftRows.map Grid.ofRows
private theorem box27029_15_gram21_left_eq : splitChild? row27029Orientation.signs box27029_15_gram21_run0 0 0 3 11 (-78836956046633) false = box27029_15_gram21_left := by decide +kernel

private def box27029_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_15_gram21_run0 0 0 3 11 (-78836956046633) true).map Grid.toRows)
private def box27029_15_gram21_right : Option (Grid 12) := box27029_15_gram21_rightRows.map Grid.ofRows
private theorem box27029_15_gram21_right_eq : splitChild? row27029Orientation.signs box27029_15_gram21_run0 0 0 3 11 (-78836956046633) true = box27029_15_gram21_right := by decide +kernel

private def box27029_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram21_left.bind (run row27029Orientation.signs 32 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341743171b5b783734174a554a154717431b03173b8a175a4b374b3b043b4a1b751a451a341a1b571b5ba75748373b1b781a451a3b873b8a1b884b381b3b483b431))).map Grid.toRows)
private def box27029_15_gram22_run0 : Option (Grid 12) := box27029_15_gram22_run0Rows.map Grid.ofRows
private theorem box27029_15_gram22_run0_eq : (box27029_15_gram21_left.bind (run row27029Orientation.signs 32 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341743171b5b783734174a554a154717431b03173b8a175a4b374b3b043b4a1b751a451a341a1b571b5ba75748373b1b781a451a3b873b8a1b884b381b3b483b431)) = box27029_15_gram22_run0 := by decide +kernel

private def box27029_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram22_run0.bind (run row27029Orientation.signs 32 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341))).map Grid.toRows)
private def box27029_15_gram22_run32 : Option (Grid 12) := box27029_15_gram22_run32Rows.map Grid.ofRows
private theorem box27029_15_gram22_run32_eq : (box27029_15_gram22_run0.bind (run row27029Orientation.signs 32 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341)) = box27029_15_gram22_run32 := by decide +kernel

private def box27029_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram22_run32.bind (run row27029Orientation.signs 2 0x74a55471))).map Grid.toRows)
private def box27029_15_gram22_run64 : Option (Grid 12) := box27029_15_gram22_run64Rows.map Grid.ofRows
private theorem box27029_15_gram22_run64_eq : (box27029_15_gram22_run32.bind (run row27029Orientation.signs 2 0x74a55471)) = box27029_15_gram22_run64 := by decide +kernel

private theorem box27029_15_gram22_run : box27029_15_gram21_left.bind (run row27029Orientation.signs 66 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341743171b5b783734174a554a154717431b03173b8a175a4b374b3b043b4a1b751a451a341a1b571b5ba75748373b1b781a451a3b873b8a1b884b381b3b483b431) = box27029_15_gram22_run64 :=
  run_from_eq row27029Orientation.signs 32 34 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341743171b5b783734174a554a154717431b03173b8a175a4b374b3b043b4a1b751a451a341a1b571b5ba75748373b1b781a451a3b873b8a1b884b381b3b483b431 box27029_15_gram22_run0_eq (run_from_eq row27029Orientation.signs 32 2 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341 box27029_15_gram22_run32_eq (box27029_15_gram22_run64_eq))

def box27029_15_gram22 : Tree 12 := .close 66 0x74a55471743154a073b871b550a3b783b753a043a341734171b574a5a175b783a0b154a154717341a4317431502121b0a3b873b871b574a5ba75a175b7835471b7517341743171b5b783734174a554a154717431b03173b8a175a4b374b3b043b4a1b751a451a341a1b571b5ba75748373b1b781a451a3b873b8a1b884b381b3b483b431
private theorem box27029_15_gram22_checked : box27029_15_gram22.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box27029_15_gram22_run (by decide +kernel)

private def box27029_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram21_right.bind (run row27029Orientation.signs 32 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b953925321b05410321064a9a3b8ba759354a4b395a3a3b1b751b051502121b0541095baa3b8a1b571b5ba7593b4b781b051b431502121b0b410b21081b353b150b1b031))).map Grid.toRows)
private def box27029_15_gram23_run0 : Option (Grid 12) := box27029_15_gram23_run0Rows.map Grid.ofRows
private theorem box27029_15_gram23_run0_eq : (box27029_15_gram21_right.bind (run row27029Orientation.signs 32 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b953925321b05410321064a9a3b8ba759354a4b395a3a3b1b751b051502121b0541095baa3b8a1b571b5ba7593b4b781b051b431502121b0b410b21081b353b150b1b031)) = box27029_15_gram23_run0 := by decide +kernel

private def box27029_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram23_run0.bind (run row27029Orientation.signs 32 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b9539253))).map Grid.toRows)
private def box27029_15_gram23_run32 : Option (Grid 12) := box27029_15_gram23_run32Rows.map Grid.ofRows
private theorem box27029_15_gram23_run32_eq : (box27029_15_gram23_run0.bind (run row27029Orientation.signs 32 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b9539253)) = box27029_15_gram23_run32 := by decide +kernel

private def box27029_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram23_run32.bind (run row27029Orientation.signs 27 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354))).map Grid.toRows)
private def box27029_15_gram23_run64 : Option (Grid 12) := box27029_15_gram23_run64Rows.map Grid.ofRows
private theorem box27029_15_gram23_run64_eq : (box27029_15_gram23_run32.bind (run row27029Orientation.signs 27 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354)) = box27029_15_gram23_run64 := by decide +kernel

private theorem box27029_15_gram23_run : box27029_15_gram21_right.bind (run row27029Orientation.signs 91 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b953925321b05410321064a9a3b8ba759354a4b395a3a3b1b751b051502121b0541095baa3b8a1b571b5ba7593b4b781b051b431502121b0b410b21081b353b150b1b031) = box27029_15_gram23_run64 :=
  run_from_eq row27029Orientation.signs 32 59 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b953925321b05410321064a9a3b8ba759354a4b395a3a3b1b751b051502121b0541095baa3b8a1b571b5ba7593b4b781b051b431502121b0b410b21081b353b150b1b031 box27029_15_gram23_run0_eq (run_from_eq row27029Orientation.signs 32 27 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b9539253 box27029_15_gram23_run32_eq (box27029_15_gram23_run64_eq))

def box27029_15_gram23 : Tree 12 := .close 91 0x9532532195403240214042305410321042a992b693549253b943904390629352a2b132b1b231423150214230213054103210b2969354905495a3b963925360b29062935232b150212130632054103210b296b9a395a3b953925360b2935232b1502121303210b296329563b49354b9a395a3b953925321b05410321064a9a3b8ba759354a4b395a3a3b1b751b051502121b0541095baa3b8a1b571b5ba7593b4b781b051b431502121b0b410b21081b353b150b1b031
private theorem box27029_15_gram23_checked : box27029_15_gram23.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram23_run (by decide +kernel)

def box27029_15_gram21 : Tree 12 := .split 2 0xb751b451 3 11 (-78836956046633) box27029_15_gram22 box27029_15_gram23
private theorem box27029_15_gram21_checked : box27029_15_gram21.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_15_gram21_run box27029_15_gram21_left_eq box27029_15_gram21_right_eq box27029_15_gram22_checked box27029_15_gram23_checked

def box27029_15_gram19 : Tree 12 := .split 0 0x0 1 11 (69419402399062) box27029_15_gram20 box27029_15_gram21
private theorem box27029_15_gram19_checked : box27029_15_gram19.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram19_run box27029_15_gram19_left_eq box27029_15_gram19_right_eq box27029_15_gram20_checked box27029_15_gram21_checked

private def box27029_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram18_right.bind (run row27029Orientation.signs 32 0x319491626152925461b252b1b231423161b0423021305410321095baba7560b232b150b1b751b251b051b231b031502121303210b15232b1b2512130b210321032b1b031))).map Grid.toRows)
private def box27029_15_gram24_run0 : Option (Grid 12) := box27029_15_gram24_run0Rows.map Grid.ofRows
private theorem box27029_15_gram24_run0_eq : (box27029_15_gram18_right.bind (run row27029Orientation.signs 32 0x319491626152925461b252b1b231423161b0423021305410321095baba7560b232b150b1b751b251b051b231b031502121303210b15232b1b2512130b210321032b1b031)) = box27029_15_gram24_run0 := by decide +kernel

private def box27029_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_15_gram24_run0.bind (run row27029Orientation.signs 2 0x31949162))).map Grid.toRows)
private def box27029_15_gram24_run32 : Option (Grid 12) := box27029_15_gram24_run32Rows.map Grid.ofRows
private theorem box27029_15_gram24_run32_eq : (box27029_15_gram24_run0.bind (run row27029Orientation.signs 2 0x31949162)) = box27029_15_gram24_run32 := by decide +kernel

private theorem box27029_15_gram24_run : box27029_15_gram18_right.bind (run row27029Orientation.signs 34 0x319491626152925461b252b1b231423161b0423021305410321095baba7560b232b150b1b751b251b051b231b031502121303210b15232b1b2512130b210321032b1b031) = box27029_15_gram24_run32 :=
  run_from_eq row27029Orientation.signs 32 2 0x319491626152925461b252b1b231423161b0423021305410321095baba7560b232b150b1b751b251b051b231b031502121303210b15232b1b2512130b210321032b1b031 box27029_15_gram24_run0_eq (box27029_15_gram24_run32_eq)

def box27029_15_gram24 : Tree 12 := .close 34 0x319491626152925461b252b1b231423161b0423021305410321095baba7560b232b150b1b751b251b051b231b031502121303210b15232b1b2512130b210321032b1b031
private theorem box27029_15_gram24_checked : box27029_15_gram24.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box27029_15_gram24_run (by decide +kernel)

def box27029_15_gram18 : Tree 12 := .split 6 0x5410b251b051502121b5b781 3 11 (-62516761348956) box27029_15_gram19 box27029_15_gram24
theorem box27029_15_gram18_checked : box27029_15_gram18.checkToFrom row27029Orientation.signs (fun _ => false) box27029_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box27029_15_gram18_run box27029_15_gram18_left_eq box27029_15_gram18_right_eq box27029_15_gram19_checked box27029_15_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
