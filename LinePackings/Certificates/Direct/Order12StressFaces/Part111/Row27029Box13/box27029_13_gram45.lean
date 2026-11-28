module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27029_13_gram45_run : box27029_13_gram19_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram19_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram19_right

private def box27029_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram19_right 0 0 1 11 (106077981028176) false).map Grid.toRows)
private def box27029_13_gram45_left : Option (Grid 12) := box27029_13_gram45_leftRows.map Grid.ofRows
private theorem box27029_13_gram45_left_eq : splitChild? row27029Orientation.signs box27029_13_gram19_right 0 0 1 11 (106077981028176) false = box27029_13_gram45_left := by decide +kernel

private def box27029_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram19_right 0 0 1 11 (106077981028176) true).map Grid.toRows)
private def box27029_13_gram45_right : Option (Grid 12) := box27029_13_gram45_rightRows.map Grid.ofRows
private theorem box27029_13_gram45_right_eq : splitChild? row27029Orientation.signs box27029_13_gram19_right 0 0 1 11 (106077981028176) true = box27029_13_gram45_right := by decide +kernel

private def box27029_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram45_left.bind (run row27029Orientation.signs 14 0xb051502121b0b051502121b0b210b031b041b431b4515431b25353b1))).map Grid.toRows)
private def box27029_13_gram46_run0 : Option (Grid 12) := box27029_13_gram46_run0Rows.map Grid.ofRows
private theorem box27029_13_gram46_run0_eq : (box27029_13_gram45_left.bind (run row27029Orientation.signs 14 0xb051502121b0b051502121b0b210b031b041b431b4515431b25353b1)) = box27029_13_gram46_run0 := by decide +kernel

private theorem box27029_13_gram46_run : box27029_13_gram45_left.bind (run row27029Orientation.signs 14 0xb051502121b0b051502121b0b210b031b041b431b4515431b25353b1) = box27029_13_gram46_run0 :=
  box27029_13_gram46_run0_eq

private def box27029_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram46_run0 0 0 3 11 (-44875592475655) false).map Grid.toRows)
private def box27029_13_gram46_left : Option (Grid 12) := box27029_13_gram46_leftRows.map Grid.ofRows
private theorem box27029_13_gram46_left_eq : splitChild? row27029Orientation.signs box27029_13_gram46_run0 0 0 3 11 (-44875592475655) false = box27029_13_gram46_left := by decide +kernel

private def box27029_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram46_run0 0 0 3 11 (-44875592475655) true).map Grid.toRows)
private def box27029_13_gram46_right : Option (Grid 12) := box27029_13_gram46_rightRows.map Grid.ofRows
private theorem box27029_13_gram46_right_eq : splitChild? row27029Orientation.signs box27029_13_gram46_run0 0 0 3 11 (-44875592475655) true = box27029_13_gram46_right := by decide +kernel

private def box27029_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram46_left.bind (run row27029Orientation.signs 1 0x81b3))).map Grid.toRows)
private def box27029_13_gram47_run0 : Option (Grid 12) := box27029_13_gram47_run0Rows.map Grid.ofRows
private theorem box27029_13_gram47_run0_eq : (box27029_13_gram46_left.bind (run row27029Orientation.signs 1 0x81b3)) = box27029_13_gram47_run0 := by decide +kernel

private theorem box27029_13_gram47_run : box27029_13_gram46_left.bind (run row27029Orientation.signs 1 0x81b3) = box27029_13_gram47_run0 :=
  box27029_13_gram47_run0_eq

private def box27029_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram47_run0 0 0 1 11 (95789780547436) false).map Grid.toRows)
private def box27029_13_gram47_left : Option (Grid 12) := box27029_13_gram47_leftRows.map Grid.ofRows
private theorem box27029_13_gram47_left_eq : splitChild? row27029Orientation.signs box27029_13_gram47_run0 0 0 1 11 (95789780547436) false = box27029_13_gram47_left := by decide +kernel

private def box27029_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram47_run0 0 0 1 11 (95789780547436) true).map Grid.toRows)
private def box27029_13_gram47_right : Option (Grid 12) := box27029_13_gram47_rightRows.map Grid.ofRows
private theorem box27029_13_gram47_right_eq : splitChild? row27029Orientation.signs box27029_13_gram47_run0 0 0 1 11 (95789780547436) true = box27029_13_gram47_right := by decide +kernel

private def box27029_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram47_left.bind (run row27029Orientation.signs 32 0x4230321042a9a4b892b6329593549254b9a395a3a3b14251423121b05410b2105210321095baa3b8a3b5a1b5ba7593b484b353b150b1b781b751b251b431b031))).map Grid.toRows)
private def box27029_13_gram48_run0 : Option (Grid 12) := box27029_13_gram48_run0Rows.map Grid.ofRows
private theorem box27029_13_gram48_run0_eq : (box27029_13_gram47_left.bind (run row27029Orientation.signs 32 0x4230321042a9a4b892b6329593549254b9a395a3a3b14251423121b05410b2105210321095baa3b8a3b5a1b5ba7593b484b353b150b1b781b751b251b431b031)) = box27029_13_gram48_run0 := by decide +kernel

private theorem box27029_13_gram48_run : box27029_13_gram47_left.bind (run row27029Orientation.signs 32 0x4230321042a9a4b892b6329593549254b9a395a3a3b14251423121b05410b2105210321095baa3b8a3b5a1b5ba7593b484b353b150b1b781b751b251b431b031) = box27029_13_gram48_run0 :=
  box27029_13_gram48_run0_eq

def box27029_13_gram48 : Tree 12 := .close 32 0x4230321042a9a4b892b6329593549254b9a395a3a3b14251423121b05410b2105210321095baa3b8a3b5a1b5ba7593b484b353b150b1b781b751b251b431b031
private theorem box27029_13_gram48_checked : box27029_13_gram48.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram48_run (by decide +kernel)

private def box27029_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram47_right.bind (run row27029Orientation.signs 32 0xb294b493b943b9629352423121404230321042a992b6b2963295b9a395a3b953a253925321b0b29693549254b9a395a35410321095ba42b693b4b9a3b953a3b14231502121b0321064a9a4b8a3b8ba75a17593b4b953b781b25121b0a3b5a1b571b5ba7593b4b781b21084b381b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram49_run0 : Option (Grid 12) := box27029_13_gram49_run0Rows.map Grid.ofRows
private theorem box27029_13_gram49_run0_eq : (box27029_13_gram47_right.bind (run row27029Orientation.signs 32 0xb294b493b943b9629352423121404230321042a992b6b2963295b9a395a3b953a253925321b0b29693549254b9a395a35410321095ba42b693b4b9a3b953a3b14231502121b0321064a9a4b8a3b8ba75a17593b4b953b781b25121b0a3b5a1b571b5ba7593b4b781b21084b381b3b25353b150b1b431b031)) = box27029_13_gram49_run0 := by decide +kernel

private def box27029_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram49_run0.bind (run row27029Orientation.signs 28 0xb294b493b943b9629352423121404230321042a992b6b2963295b9a395a3b953a253925321b0b29693549254b9a395a35410321095ba42b6))).map Grid.toRows)
private def box27029_13_gram49_run32 : Option (Grid 12) := box27029_13_gram49_run32Rows.map Grid.ofRows
private theorem box27029_13_gram49_run32_eq : (box27029_13_gram49_run0.bind (run row27029Orientation.signs 28 0xb294b493b943b9629352423121404230321042a992b6b2963295b9a395a3b953a253925321b0b29693549254b9a395a35410321095ba42b6)) = box27029_13_gram49_run32 := by decide +kernel

private theorem box27029_13_gram49_run : box27029_13_gram47_right.bind (run row27029Orientation.signs 60 0xb294b493b943b9629352423121404230321042a992b6b2963295b9a395a3b953a253925321b0b29693549254b9a395a35410321095ba42b693b4b9a3b953a3b14231502121b0321064a9a4b8a3b8ba75a17593b4b953b781b25121b0a3b5a1b571b5ba7593b4b781b21084b381b3b25353b150b1b431b031) = box27029_13_gram49_run32 :=
  run_from_eq row27029Orientation.signs 32 28 0xb294b493b943b9629352423121404230321042a992b6b2963295b9a395a3b953a253925321b0b29693549254b9a395a35410321095ba42b693b4b9a3b953a3b14231502121b0321064a9a4b8a3b8ba75a17593b4b953b781b25121b0a3b5a1b571b5ba7593b4b781b21084b381b3b25353b150b1b431b031 box27029_13_gram49_run0_eq (box27029_13_gram49_run32_eq)

def box27029_13_gram49 : Tree 12 := .close 60 0xb294b493b943b9629352423121404230321042a992b6b2963295b9a395a3b953a253925321b0b29693549254b9a395a35410321095ba42b693b4b9a3b953a3b14231502121b0321064a9a4b8a3b8ba75a17593b4b953b781b25121b0a3b5a1b571b5ba7593b4b781b21084b381b3b25353b150b1b431b031
private theorem box27029_13_gram49_checked : box27029_13_gram49.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram49_run (by decide +kernel)

def box27029_13_gram47 : Tree 12 := .split 1 0x81b3 1 11 (95789780547436) box27029_13_gram48 box27029_13_gram49
private theorem box27029_13_gram47_checked : box27029_13_gram47.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram47_run box27029_13_gram47_left_eq box27029_13_gram47_right_eq box27029_13_gram48_checked box27029_13_gram49_checked

private def box27029_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram46_right.bind (run row27029Orientation.signs 32 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b7215021213063205310321032b1b25150212130321032b1b25121303210804365b232b1b25121b0b21063b484b380b3b253605253b132b150b1b251b051b431b031502121b0))).map Grid.toRows)
private def box27029_13_gram50_run0 : Option (Grid 12) := box27029_13_gram50_run0Rows.map Grid.ofRows
private theorem box27029_13_gram50_run0_eq : (box27029_13_gram46_right.bind (run row27029Orientation.signs 32 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b7215021213063205310321032b1b25150212130321032b1b25121303210804365b232b1b25121b0b21063b484b380b3b253605253b132b150b1b251b051b431b031502121b0)) = box27029_13_gram50_run0 := by decide +kernel

private def box27029_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram50_run0.bind (run row27029Orientation.signs 32 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b72150212130))).map Grid.toRows)
private def box27029_13_gram50_run32 : Option (Grid 12) := box27029_13_gram50_run32Rows.map Grid.ofRows
private theorem box27029_13_gram50_run32_eq : (box27029_13_gram50_run0.bind (run row27029Orientation.signs 32 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b72150212130)) = box27029_13_gram50_run32 := by decide +kernel

private def box27029_13_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram50_run32.bind (run row27029Orientation.signs 25 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b5))).map Grid.toRows)
private def box27029_13_gram50_run64 : Option (Grid 12) := box27029_13_gram50_run64Rows.map Grid.ofRows
private theorem box27029_13_gram50_run64_eq : (box27029_13_gram50_run32.bind (run row27029Orientation.signs 25 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b5)) = box27029_13_gram50_run64 := by decide +kernel

private theorem box27029_13_gram50_run : box27029_13_gram46_right.bind (run row27029Orientation.signs 89 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b7215021213063205310321032b1b25150212130321032b1b25121303210804365b232b1b25121b0b21063b484b380b3b253605253b132b150b1b251b051b431b031502121b0) = box27029_13_gram50_run64 :=
  run_from_eq row27029Orientation.signs 32 57 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b7215021213063205310321032b1b25150212130321032b1b25121303210804365b232b1b25121b0b21063b484b380b3b253605253b132b150b1b251b051b431b031502121b0 box27029_13_gram50_run0_eq (run_from_eq row27029Orientation.signs 32 25 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b72150212130 box27029_13_gram50_run32_eq (box27029_13_gram50_run64_eq))

def box27029_13_gram50 : Tree 12 := .close 89 0x42b664b36352423121305310321064a9a475a6b365b3a382635232b1b25174215021a2802130541053103210a3b773b571b574a5ba7565b3a0826352a3b132b1b751b251a0514231b7215021a2802130541053103210a3b873b8a1b571b5ba7565b382b332b1b751b251a051b7215021213063205310321032b1b25150212130321032b1b25121303210804365b232b1b25121b0b21063b484b380b3b253605253b132b150b1b251b051b431b031502121b0
private theorem box27029_13_gram50_checked : box27029_13_gram50.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram50_run (by decide +kernel)

def box27029_13_gram46 : Tree 12 := .split 14 0xb051502121b0b051502121b0b210b031b041b431b4515431b25353b1 3 11 (-44875592475655) box27029_13_gram47 box27029_13_gram50
private theorem box27029_13_gram46_checked : box27029_13_gram46.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram46_run box27029_13_gram46_left_eq box27029_13_gram46_right_eq box27029_13_gram47_checked box27029_13_gram50_checked

private def box27029_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram45_right.bind (run row27029Orientation.signs 3 0xb781b451b051))).map Grid.toRows)
private def box27029_13_gram51_run0 : Option (Grid 12) := box27029_13_gram51_run0Rows.map Grid.ofRows
private theorem box27029_13_gram51_run0_eq : (box27029_13_gram45_right.bind (run row27029Orientation.signs 3 0xb781b451b051)) = box27029_13_gram51_run0 := by decide +kernel

private theorem box27029_13_gram51_run : box27029_13_gram45_right.bind (run row27029Orientation.signs 3 0xb781b451b051) = box27029_13_gram51_run0 :=
  box27029_13_gram51_run0_eq

private def box27029_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram51_run0 0 0 3 11 (-44875592475655) false).map Grid.toRows)
private def box27029_13_gram51_left : Option (Grid 12) := box27029_13_gram51_leftRows.map Grid.ofRows
private theorem box27029_13_gram51_left_eq : splitChild? row27029Orientation.signs box27029_13_gram51_run0 0 0 3 11 (-44875592475655) false = box27029_13_gram51_left := by decide +kernel

private def box27029_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram51_run0 0 0 3 11 (-44875592475655) true).map Grid.toRows)
private def box27029_13_gram51_right : Option (Grid 12) := box27029_13_gram51_rightRows.map Grid.ofRows
private theorem box27029_13_gram51_right_eq : splitChild? row27029Orientation.signs box27029_13_gram51_run0 0 0 3 11 (-44875592475655) true = box27029_13_gram51_right := by decide +kernel

private theorem box27029_13_gram52_run : box27029_13_gram51_left.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram51_left :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram51_left

private def box27029_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram51_left 0 0 1 11 (116366181508916) false).map Grid.toRows)
private def box27029_13_gram52_left : Option (Grid 12) := box27029_13_gram52_leftRows.map Grid.ofRows
private theorem box27029_13_gram52_left_eq : splitChild? row27029Orientation.signs box27029_13_gram51_left 0 0 1 11 (116366181508916) false = box27029_13_gram52_left := by decide +kernel

private def box27029_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram51_left 0 0 1 11 (116366181508916) true).map Grid.toRows)
private def box27029_13_gram52_right : Option (Grid 12) := box27029_13_gram52_rightRows.map Grid.ofRows
private theorem box27029_13_gram52_right_eq : splitChild? row27029Orientation.signs box27029_13_gram51_left 0 0 1 11 (116366181508916) true = box27029_13_gram52_right := by decide +kernel

private def box27029_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram52_left.bind (run row27029Orientation.signs 12 0x95baa4b8a3b8a3b5ba75b78181b3814384b3b431b410b031))).map Grid.toRows)
private def box27029_13_gram53_run0 : Option (Grid 12) := box27029_13_gram53_run0Rows.map Grid.ofRows
private theorem box27029_13_gram53_run0_eq : (box27029_13_gram52_left.bind (run row27029Orientation.signs 12 0x95baa4b8a3b8a3b5ba75b78181b3814384b3b431b410b031)) = box27029_13_gram53_run0 := by decide +kernel

private theorem box27029_13_gram53_run : box27029_13_gram52_left.bind (run row27029Orientation.signs 12 0x95baa4b8a3b8a3b5ba75b78181b3814384b3b431b410b031) = box27029_13_gram53_run0 :=
  box27029_13_gram53_run0_eq

private def box27029_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram53_run0 0 0 3 11 (-53472242662319) false).map Grid.toRows)
private def box27029_13_gram53_left : Option (Grid 12) := box27029_13_gram53_leftRows.map Grid.ofRows
private theorem box27029_13_gram53_left_eq : splitChild? row27029Orientation.signs box27029_13_gram53_run0 0 0 3 11 (-53472242662319) false = box27029_13_gram53_left := by decide +kernel

private def box27029_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram53_run0 0 0 3 11 (-53472242662319) true).map Grid.toRows)
private def box27029_13_gram53_right : Option (Grid 12) := box27029_13_gram53_rightRows.map Grid.ofRows
private theorem box27029_13_gram53_right_eq : splitChild? row27029Orientation.signs box27029_13_gram53_run0 0 0 3 11 (-53472242662319) true = box27029_13_gram53_right := by decide +kernel

private def box27029_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram53_left.bind (run row27029Orientation.signs 31 0x954090b660b49054b9a395a3ba53905164a9a3b8a875a3b491a4a694935485b395a3ba53854164b064a9a4b8a3b8a3b493b484b354b353b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram54_run0 : Option (Grid 12) := box27029_13_gram54_run0Rows.map Grid.ofRows
private theorem box27029_13_gram54_run0_eq : (box27029_13_gram53_left.bind (run row27029Orientation.signs 31 0x954090b660b49054b9a395a3ba53905164a9a3b8a875a3b491a4a694935485b395a3ba53854164b064a9a4b8a3b8a3b493b484b354b353b150b1b431b031)) = box27029_13_gram54_run0 := by decide +kernel

private theorem box27029_13_gram54_run : box27029_13_gram53_left.bind (run row27029Orientation.signs 31 0x954090b660b49054b9a395a3ba53905164a9a3b8a875a3b491a4a694935485b395a3ba53854164b064a9a4b8a3b8a3b493b484b354b353b150b1b431b031) = box27029_13_gram54_run0 :=
  box27029_13_gram54_run0_eq

def box27029_13_gram54 : Tree 12 := .close 31 0x954090b660b49054b9a395a3ba53905164a9a3b8a875a3b491a4a694935485b395a3ba53854164b064a9a4b8a3b8a3b493b484b354b353b150b1b431b031
private theorem box27029_13_gram54_checked : box27029_13_gram54.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram54_run (by decide +kernel)

private def box27029_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram53_right.bind (run row27029Orientation.signs 32 0x32b6b296639593b465b395a3b9639253b943935263203210a3b892b63295a875a3b463b460b49354925485b3b9a395a3ba5385b142818271425121b0b21064a9a4b8a3b493b484b354b381b3b2538543605254b153b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram55_run0 : Option (Grid 12) := box27029_13_gram55_run0Rows.map Grid.ofRows
private theorem box27029_13_gram55_run0_eq : (box27029_13_gram53_right.bind (run row27029Orientation.signs 32 0x32b6b296639593b465b395a3b9639253b943935263203210a3b892b63295a875a3b463b460b49354925485b3b9a395a3ba5385b142818271425121b0b21064a9a4b8a3b493b484b354b381b3b2538543605254b153b150b1b431b031)) = box27029_13_gram55_run0 := by decide +kernel

private def box27029_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram55_run0.bind (run row27029Orientation.signs 14 0x32b6b296639593b465b395a3b9639253b943935263203210a3b892b6))).map Grid.toRows)
private def box27029_13_gram55_run32 : Option (Grid 12) := box27029_13_gram55_run32Rows.map Grid.ofRows
private theorem box27029_13_gram55_run32_eq : (box27029_13_gram55_run0.bind (run row27029Orientation.signs 14 0x32b6b296639593b465b395a3b9639253b943935263203210a3b892b6)) = box27029_13_gram55_run32 := by decide +kernel

private theorem box27029_13_gram55_run : box27029_13_gram53_right.bind (run row27029Orientation.signs 46 0x32b6b296639593b465b395a3b9639253b943935263203210a3b892b63295a875a3b463b460b49354925485b3b9a395a3ba5385b142818271425121b0b21064a9a4b8a3b493b484b354b381b3b2538543605254b153b150b1b431b031) = box27029_13_gram55_run32 :=
  run_from_eq row27029Orientation.signs 32 14 0x32b6b296639593b465b395a3b9639253b943935263203210a3b892b63295a875a3b463b460b49354925485b3b9a395a3ba5385b142818271425121b0b21064a9a4b8a3b493b484b354b381b3b2538543605254b153b150b1b431b031 box27029_13_gram55_run0_eq (box27029_13_gram55_run32_eq)

def box27029_13_gram55 : Tree 12 := .close 46 0x32b6b296639593b465b395a3b9639253b943935263203210a3b892b63295a875a3b463b460b49354925485b3b9a395a3ba5385b142818271425121b0b21064a9a4b8a3b493b484b354b381b3b2538543605254b153b150b1b431b031
private theorem box27029_13_gram55_checked : box27029_13_gram55.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram55_run (by decide +kernel)

def box27029_13_gram53 : Tree 12 := .split 12 0x95baa4b8a3b8a3b5ba75b78181b3814384b3b431b410b031 3 11 (-53472242662319) box27029_13_gram54 box27029_13_gram55
private theorem box27029_13_gram53_checked : box27029_13_gram53.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram53_run box27029_13_gram53_left_eq box27029_13_gram53_right_eq box27029_13_gram54_checked box27029_13_gram55_checked

private def box27029_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram52_right.bind (run row27029Orientation.signs 10 0x64a9a4b884b3b431b41061b5b05353b150b1b031))).map Grid.toRows)
private def box27029_13_gram56_run0 : Option (Grid 12) := box27029_13_gram56_run0Rows.map Grid.ofRows
private theorem box27029_13_gram56_run0_eq : (box27029_13_gram52_right.bind (run row27029Orientation.signs 10 0x64a9a4b884b3b431b41061b5b05353b150b1b031)) = box27029_13_gram56_run0 := by decide +kernel

private theorem box27029_13_gram56_run : box27029_13_gram52_right.bind (run row27029Orientation.signs 10 0x64a9a4b884b3b431b41061b5b05353b150b1b031) = box27029_13_gram56_run0 :=
  box27029_13_gram56_run0_eq

private def box27029_13_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram56_run0 0 0 3 11 (-53472242662319) false).map Grid.toRows)
private def box27029_13_gram56_left : Option (Grid 12) := box27029_13_gram56_leftRows.map Grid.ofRows
private theorem box27029_13_gram56_left_eq : splitChild? row27029Orientation.signs box27029_13_gram56_run0 0 0 3 11 (-53472242662319) false = box27029_13_gram56_left := by decide +kernel

private def box27029_13_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram56_run0 0 0 3 11 (-53472242662319) true).map Grid.toRows)
private def box27029_13_gram56_right : Option (Grid 12) := box27029_13_gram56_rightRows.map Grid.ofRows
private theorem box27029_13_gram56_right_eq : splitChild? row27029Orientation.signs box27029_13_gram56_run0 0 0 3 11 (-53472242662319) true = box27029_13_gram56_right := by decide +kernel

private def box27029_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram56_left.bind (run row27029Orientation.signs 32 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783ba53b753637276b1b7818271854161b02180325074a573a5a3b463b482b381b38143804350b1325064a9a4b8a3b873b8a3b584b354b3b04353b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram57_run0 : Option (Grid 12) := box27029_13_gram57_run0Rows.map Grid.ofRows
private theorem box27029_13_gram57_run0_eq : (box27029_13_gram56_left.bind (run row27029Orientation.signs 32 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783ba53b753637276b1b7818271854161b02180325074a573a5a3b463b482b381b38143804350b1325064a9a4b8a3b873b8a3b584b354b3b04353b150b1b431b031)) = box27029_13_gram57_run0 := by decide +kernel

private def box27029_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram57_run0.bind (run row27029Orientation.signs 32 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783))).map Grid.toRows)
private def box27029_13_gram57_run32 : Option (Grid 12) := box27029_13_gram57_run32Rows.map Grid.ofRows
private theorem box27029_13_gram57_run32_eq : (box27029_13_gram57_run0.bind (run row27029Orientation.signs 32 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783)) = box27029_13_gram57_run32 := by decide +kernel

private def box27029_13_gram57_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram57_run32.bind (run row27029Orientation.signs 21 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b363727642))).map Grid.toRows)
private def box27029_13_gram57_run64 : Option (Grid 12) := box27029_13_gram57_run64Rows.map Grid.ofRows
private theorem box27029_13_gram57_run64_eq : (box27029_13_gram57_run32.bind (run row27029Orientation.signs 21 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b363727642)) = box27029_13_gram57_run64 := by decide +kernel

private theorem box27029_13_gram57_run : box27029_13_gram56_left.bind (run row27029Orientation.signs 85 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783ba53b753637276b1b7818271854161b02180325074a573a5a3b463b482b381b38143804350b1325064a9a4b8a3b873b8a3b584b354b3b04353b150b1b431b031) = box27029_13_gram57_run64 :=
  run_from_eq row27029Orientation.signs 32 53 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783ba53b753637276b1b7818271854161b02180325074a573a5a3b463b482b381b38143804350b1325064a9a4b8a3b873b8a3b584b354b3b04353b150b1b431b031 box27029_13_gram57_run0_eq (run_from_eq row27029Orientation.signs 32 21 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783 box27029_13_gram57_run32_eq (box27029_13_gram57_run64_eq))

def box27029_13_gram57 : Tree 12 := .close 85 0xb06464b3b4a3b0a3ba83a0436372a072764264a9a3b8b4a873a8a875a3b463b460b4a8b3a6b36372764270b1748142714231218074ba64a9a3b885a782a771b573a5ba75a3b463b4a8b3a6b3a4b3b783b753a25364a9a3b873b873a5ba75a875a3b4a8b3a6b385b3b783ba53b753637276b1b7818271854161b02180325074a573a5a3b463b482b381b38143804350b1325064a9a4b8a3b873b8a3b584b354b3b04353b150b1b431b031
private theorem box27029_13_gram57_checked : box27029_13_gram57.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram56_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram57_run (by decide +kernel)

private def box27029_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram56_right.bind (run row27029Orientation.signs 32 0x542052a742b664b3b253a253635242312180321064a9a6b365b3827121806350a3b871b5a385ba75a87585b365b385b1b781827185416350a3b463b460b465b381b38143804365b163b161b021b064a9a4b8a3b863b484b354b3b25353b160b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram58_run0 : Option (Grid 12) := box27029_13_gram58_run0Rows.map Grid.ofRows
private theorem box27029_13_gram58_run0_eq : (box27029_13_gram56_right.bind (run row27029Orientation.signs 32 0x542052a742b664b3b253a253635242312180321064a9a6b365b3827121806350a3b871b5a385ba75a87585b365b385b1b781827185416350a3b463b460b465b381b38143804365b163b161b021b064a9a4b8a3b863b484b354b3b25353b160b150b1b431b031)) = box27029_13_gram58_run0 := by decide +kernel

private def box27029_13_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram58_run0.bind (run row27029Orientation.signs 19 0x542052a742b664b3b253a253635242312180321064a9a6b365b3827121806350a3b871b5a385))).map Grid.toRows)
private def box27029_13_gram58_run32 : Option (Grid 12) := box27029_13_gram58_run32Rows.map Grid.ofRows
private theorem box27029_13_gram58_run32_eq : (box27029_13_gram58_run0.bind (run row27029Orientation.signs 19 0x542052a742b664b3b253a253635242312180321064a9a6b365b3827121806350a3b871b5a385)) = box27029_13_gram58_run32 := by decide +kernel

private theorem box27029_13_gram58_run : box27029_13_gram56_right.bind (run row27029Orientation.signs 51 0x542052a742b664b3b253a253635242312180321064a9a6b365b3827121806350a3b871b5a385ba75a87585b365b385b1b781827185416350a3b463b460b465b381b38143804365b163b161b021b064a9a4b8a3b863b484b354b3b25353b160b150b1b431b031) = box27029_13_gram58_run32 :=
  run_from_eq row27029Orientation.signs 32 19 0x542052a742b664b3b253a253635242312180321064a9a6b365b3827121806350a3b871b5a385ba75a87585b365b385b1b781827185416350a3b463b460b465b381b38143804365b163b161b021b064a9a4b8a3b863b484b354b3b25353b160b150b1b431b031 box27029_13_gram58_run0_eq (box27029_13_gram58_run32_eq)

def box27029_13_gram58 : Tree 12 := .close 51 0x542052a742b664b3b253a253635242312180321064a9a6b365b3827121806350a3b871b5a385ba75a87585b365b385b1b781827185416350a3b463b460b465b381b38143804365b163b161b021b064a9a4b8a3b863b484b354b3b25353b160b150b1b431b031
private theorem box27029_13_gram58_checked : box27029_13_gram58.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram56_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram58_run (by decide +kernel)

def box27029_13_gram56 : Tree 12 := .split 10 0x64a9a4b884b3b431b41061b5b05353b150b1b031 3 11 (-53472242662319) box27029_13_gram57 box27029_13_gram58
private theorem box27029_13_gram56_checked : box27029_13_gram56.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram52_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram56_run box27029_13_gram56_left_eq box27029_13_gram56_right_eq box27029_13_gram57_checked box27029_13_gram58_checked

def box27029_13_gram52 : Tree 12 := .split 0 0x0 1 11 (116366181508916) box27029_13_gram53 box27029_13_gram56
private theorem box27029_13_gram52_checked : box27029_13_gram52.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box27029_13_gram52_run box27029_13_gram52_left_eq box27029_13_gram52_right_eq box27029_13_gram53_checked box27029_13_gram56_checked

private theorem box27029_13_gram59_run : box27029_13_gram51_right.bind (run row27029Orientation.signs 0 0x0) = box27029_13_gram51_right :=
  run_from_zero row27029Orientation.signs 0 box27029_13_gram51_right

private def box27029_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram51_right 0 0 1 11 (116366181508916) false).map Grid.toRows)
private def box27029_13_gram59_left : Option (Grid 12) := box27029_13_gram59_leftRows.map Grid.ofRows
private theorem box27029_13_gram59_left_eq : splitChild? row27029Orientation.signs box27029_13_gram51_right 0 0 1 11 (116366181508916) false = box27029_13_gram59_left := by decide +kernel

private def box27029_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram51_right 0 0 1 11 (116366181508916) true).map Grid.toRows)
private def box27029_13_gram59_right : Option (Grid 12) := box27029_13_gram59_rightRows.map Grid.ofRows
private theorem box27029_13_gram59_right_eq : splitChild? row27029Orientation.signs box27029_13_gram51_right 0 0 1 11 (116366181508916) true = box27029_13_gram59_right := by decide +kernel

private def box27029_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram59_left.bind (run row27029Orientation.signs 32 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b963635293b465b3b9536352321093b465b3b95321b063203210b25321b0328093b4b953b2538043652161b021b03280b21093b463b484b380b3605253b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram60_run0 : Option (Grid 12) := box27029_13_gram60_run0Rows.map Grid.ofRows
private theorem box27029_13_gram60_run0_eq : (box27029_13_gram59_left.bind (run row27029Orientation.signs 32 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b963635293b465b3b9536352321093b465b3b95321b063203210b25321b0328093b4b953b2538043652161b021b03280b21093b463b484b380b3605253b150b1b431b031)) = box27029_13_gram60_run0 := by decide +kernel

private def box27029_13_gram60_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram60_run0.bind (run row27029Orientation.signs 32 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b9636352))).map Grid.toRows)
private def box27029_13_gram60_run32 : Option (Grid 12) := box27029_13_gram60_run32Rows.map Grid.ofRows
private theorem box27029_13_gram60_run32_eq : (box27029_13_gram60_run0.bind (run row27029Orientation.signs 32 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b9636352)) = box27029_13_gram60_run32 := by decide +kernel

private def box27029_13_gram60_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram60_run32.bind (run row27029Orientation.signs 31 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296))).map Grid.toRows)
private def box27029_13_gram60_run64 : Option (Grid 12) := box27029_13_gram60_run64Rows.map Grid.ofRows
private theorem box27029_13_gram60_run64_eq : (box27029_13_gram60_run32.bind (run row27029Orientation.signs 31 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296)) = box27029_13_gram60_run64 := by decide +kernel

private theorem box27029_13_gram60_run : box27029_13_gram59_left.bind (run row27029Orientation.signs 95 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b963635293b465b3b9536352321093b465b3b95321b063203210b25321b0328093b4b953b2538043652161b021b03280b21093b463b484b380b3605253b150b1b431b031) = box27029_13_gram60_run64 :=
  run_from_eq row27029Orientation.signs 32 63 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b963635293b465b3b9536352321093b465b3b95321b063203210b25321b0328093b4b953b2538043652161b021b03280b21093b463b484b380b3605253b150b1b431b031 box27029_13_gram60_run0_eq (run_from_eq row27029Orientation.signs 32 31 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b9636352 box27029_13_gram60_run32_eq (box27029_13_gram60_run64_eq))

def box27029_13_gram60 : Tree 12 := .close 95 0xba93a382a3727352b932a3b132404230321042b932b9a2975297b29697a5a195ba7593b4b9639253b94391436352953232b14231b72121b0321095a7b296a1b597a593b4a39495b365b392b382b391b3b963b943635221b03210b26593b465b3b963b943635293b463b465b364b3b963635221b0b26593b465b3b963635293b465b3b9536352321093b465b3b95321b063203210b25321b0328093b4b953b2538043652161b021b03280b21093b463b484b380b3605253b150b1b431b031
private theorem box27029_13_gram60_checked : box27029_13_gram60.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram59_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram60_run (by decide +kernel)

private def box27029_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram59_right.bind (run row27029Orientation.signs 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031))).map Grid.toRows)
private def box27029_13_gram61_run0 : Option (Grid 12) := box27029_13_gram61_run0Rows.map Grid.ofRows
private theorem box27029_13_gram61_run0_eq : (box27029_13_gram59_right.bind (run row27029Orientation.signs 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031)) = box27029_13_gram61_run0 := by decide +kernel

private theorem box27029_13_gram61_run : box27029_13_gram59_right.bind (run row27029Orientation.signs 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031) = box27029_13_gram61_run0 :=
  box27029_13_gram61_run0_eq

private def box27029_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram61_run0 0 0 3 11 (-36278942288992) false).map Grid.toRows)
private def box27029_13_gram61_left : Option (Grid 12) := box27029_13_gram61_leftRows.map Grid.ofRows
private theorem box27029_13_gram61_left_eq : splitChild? row27029Orientation.signs box27029_13_gram61_run0 0 0 3 11 (-36278942288992) false = box27029_13_gram61_left := by decide +kernel

private def box27029_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27029Orientation.signs box27029_13_gram61_run0 0 0 3 11 (-36278942288992) true).map Grid.toRows)
private def box27029_13_gram61_right : Option (Grid 12) := box27029_13_gram61_rightRows.map Grid.ofRows
private theorem box27029_13_gram61_right_eq : splitChild? row27029Orientation.signs box27029_13_gram61_run0 0 0 3 11 (-36278942288992) true = box27029_13_gram61_right := by decide +kernel

private def box27029_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram61_left.bind (run row27029Orientation.signs 32 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a3828271218063506320321064a9a4b8a385ba75a87593b485b3b953a25385b1b781827132802180a3b493b465b385438143804363b161b0a4b8a3b884b354b382b3b25353b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram62_run0 : Option (Grid 12) := box27029_13_gram62_run0Rows.map Grid.ofRows
private theorem box27029_13_gram62_run0_eq : (box27029_13_gram61_left.bind (run row27029Orientation.signs 32 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a3828271218063506320321064a9a4b8a385ba75a87593b485b3b953a25385b1b781827132802180a3b493b465b385438143804363b161b0a4b8a3b884b354b382b3b25353b150b1b431b031)) = box27029_13_gram62_run0 := by decide +kernel

private def box27029_13_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram62_run0.bind (run row27029Orientation.signs 32 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a38282712180635063203210))).map Grid.toRows)
private def box27029_13_gram62_run32 : Option (Grid 12) := box27029_13_gram62_run32Rows.map Grid.ofRows
private theorem box27029_13_gram62_run32_eq : (box27029_13_gram62_run0.bind (run row27029Orientation.signs 32 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a38282712180635063203210)) = box27029_13_gram62_run32 := by decide +kernel

private def box27029_13_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram62_run32.bind (run row27029Orientation.signs 1 0x32b6))).map Grid.toRows)
private def box27029_13_gram62_run64 : Option (Grid 12) := box27029_13_gram62_run64Rows.map Grid.ofRows
private theorem box27029_13_gram62_run64_eq : (box27029_13_gram62_run32.bind (run row27029Orientation.signs 1 0x32b6)) = box27029_13_gram62_run64 := by decide +kernel

private theorem box27029_13_gram62_run : box27029_13_gram61_left.bind (run row27029Orientation.signs 65 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a3828271218063506320321064a9a4b8a385ba75a87593b485b3b953a25385b1b781827132802180a3b493b465b385438143804363b161b0a4b8a3b884b354b382b3b25353b150b1b431b031) = box27029_13_gram62_run64 :=
  run_from_eq row27029Orientation.signs 32 33 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a3828271218063506320321064a9a4b8a385ba75a87593b485b3b953a25385b1b781827132802180a3b493b465b385438143804363b161b0a4b8a3b884b354b382b3b25353b150b1b431b031 box27029_13_gram62_run0_eq (run_from_eq row27029Orientation.signs 32 1 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a38282712180635063203210 box27029_13_gram62_run32_eq (box27029_13_gram62_run64_eq))

def box27029_13_gram62 : Tree 12 := .close 65 0x32b6b296639593b463b492b4b264925465b364b3b9a395a3b963ba53b25363524231321095ba64a9a3b8a3b493b463b4a6b365b3b953a3828271218063506320321064a9a4b8a385ba75a87593b485b3b953a25385b1b781827132802180a3b493b465b385438143804363b161b0a4b8a3b884b354b382b3b25353b150b1b431b031
private theorem box27029_13_gram62_checked : box27029_13_gram62.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram62_run (by decide +kernel)

private def box27029_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram61_right.bind (run row27029Orientation.signs 32 0x3240321042b992b6b29692b4b9a3b283b963ba539253a3826352827142314280328021803210a3b8a287a3b5ba7593b465b382b3b95381438043b72121b0328063506320b21063b832b893b465b384b380b3b283b953b25353b160b150b1b431b031))).map Grid.toRows)
private def box27029_13_gram63_run0 : Option (Grid 12) := box27029_13_gram63_run0Rows.map Grid.ofRows
private theorem box27029_13_gram63_run0_eq : (box27029_13_gram61_right.bind (run row27029Orientation.signs 32 0x3240321042b992b6b29692b4b9a3b283b963ba539253a3826352827142314280328021803210a3b8a287a3b5ba7593b465b382b3b95381438043b72121b0328063506320b21063b832b893b465b384b380b3b283b953b25353b160b150b1b431b031)) = box27029_13_gram63_run0 := by decide +kernel

private def box27029_13_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram63_run0.bind (run row27029Orientation.signs 17 0x3240321042b992b6b29692b4b9a3b283b963ba539253a38263528271423142803280))).map Grid.toRows)
private def box27029_13_gram63_run32 : Option (Grid 12) := box27029_13_gram63_run32Rows.map Grid.ofRows
private theorem box27029_13_gram63_run32_eq : (box27029_13_gram63_run0.bind (run row27029Orientation.signs 17 0x3240321042b992b6b29692b4b9a3b283b963ba539253a38263528271423142803280)) = box27029_13_gram63_run32 := by decide +kernel

private theorem box27029_13_gram63_run : box27029_13_gram61_right.bind (run row27029Orientation.signs 49 0x3240321042b992b6b29692b4b9a3b283b963ba539253a3826352827142314280328021803210a3b8a287a3b5ba7593b465b382b3b95381438043b72121b0328063506320b21063b832b893b465b384b380b3b283b953b25353b160b150b1b431b031) = box27029_13_gram63_run32 :=
  run_from_eq row27029Orientation.signs 32 17 0x3240321042b992b6b29692b4b9a3b283b963ba539253a3826352827142314280328021803210a3b8a287a3b5ba7593b465b382b3b95381438043b72121b0328063506320b21063b832b893b465b384b380b3b283b953b25353b160b150b1b431b031 box27029_13_gram63_run0_eq (box27029_13_gram63_run32_eq)

def box27029_13_gram63 : Tree 12 := .close 49 0x3240321042b992b6b29692b4b9a3b283b963ba539253a3826352827142314280328021803210a3b8a287a3b5ba7593b465b382b3b95381438043b72121b0328063506320b21063b832b893b465b384b380b3b283b953b25353b160b150b1b431b031
private theorem box27029_13_gram63_checked : box27029_13_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box27029_13_gram63_run (by decide +kernel)

def box27029_13_gram61 : Tree 12 := .split 20 0x63203210328063b8804365b1867161b021b0b21071b561b593b484b3b253605250b1b781b431b031 3 11 (-36278942288992) box27029_13_gram62 box27029_13_gram63
private theorem box27029_13_gram61_checked : box27029_13_gram61.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram59_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram61_run box27029_13_gram61_left_eq box27029_13_gram61_right_eq box27029_13_gram62_checked box27029_13_gram63_checked

def box27029_13_gram59 : Tree 12 := .split 0 0x0 1 11 (116366181508916) box27029_13_gram60 box27029_13_gram61
private theorem box27029_13_gram59_checked : box27029_13_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram51_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram59_run box27029_13_gram59_left_eq box27029_13_gram59_right_eq box27029_13_gram60_checked box27029_13_gram61_checked

def box27029_13_gram51 : Tree 12 := .split 3 0xb781b451b051 3 11 (-44875592475655) box27029_13_gram52 box27029_13_gram59
private theorem box27029_13_gram51_checked : box27029_13_gram51.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram45_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram51_run box27029_13_gram51_left_eq box27029_13_gram51_right_eq box27029_13_gram52_checked box27029_13_gram59_checked

def box27029_13_gram45 : Tree 12 := .split 0 0x0 1 11 (106077981028176) box27029_13_gram46 box27029_13_gram51
theorem box27029_13_gram45_checked : box27029_13_gram45.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27029_13_gram45_run box27029_13_gram45_left_eq box27029_13_gram45_right_eq box27029_13_gram46_checked box27029_13_gram51_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
