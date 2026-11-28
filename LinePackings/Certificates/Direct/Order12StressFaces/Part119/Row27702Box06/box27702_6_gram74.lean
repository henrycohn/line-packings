module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

/-! # Gram checks for row 27702 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram0_right.bind (run row27702Orientation.signs 7 0xa1b5b184849398b143b1ba81b041))).map Grid.toRows)
private def box27702_6_gram74_run0 : Option (Grid 12) := box27702_6_gram74_run0Rows.map Grid.ofRows
private theorem box27702_6_gram74_run0_eq : (box27702_6_gram0_right.bind (run row27702Orientation.signs 7 0xa1b5b184849398b143b1ba81b041)) = box27702_6_gram74_run0 := by decide +kernel

private theorem box27702_6_gram74_run : box27702_6_gram0_right.bind (run row27702Orientation.signs 7 0xa1b5b184849398b143b1ba81b041) = box27702_6_gram74_run0 :=
  box27702_6_gram74_run0_eq

private def box27702_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram74_run0 0 0 3 11 (-99603385912772) false).map Grid.toRows)
private def box27702_6_gram74_left : Option (Grid 12) := box27702_6_gram74_leftRows.map Grid.ofRows
private theorem box27702_6_gram74_left_eq : splitChild? row27702Orientation.signs box27702_6_gram74_run0 0 0 3 11 (-99603385912772) false = box27702_6_gram74_left := by decide +kernel

private def box27702_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram74_run0 0 0 3 11 (-99603385912772) true).map Grid.toRows)
private def box27702_6_gram74_right : Option (Grid 12) := box27702_6_gram74_rightRows.map Grid.ofRows
private theorem box27702_6_gram74_right_eq : splitChild? row27702Orientation.signs box27702_6_gram74_run0 0 0 3 11 (-99603385912772) true = box27702_6_gram74_right := by decide +kernel

private def box27702_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram74_left.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_6_gram75_run0 : Option (Grid 12) := box27702_6_gram75_run0Rows.map Grid.ofRows
private theorem box27702_6_gram75_run0_eq : (box27702_6_gram74_left.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_6_gram75_run0 := by decide +kernel

private theorem box27702_6_gram75_run : box27702_6_gram74_left.bind (run row27702Orientation.signs 1 0x43b1) = box27702_6_gram75_run0 :=
  box27702_6_gram75_run0_eq

def box27702_6_gram75 : Tree 12 := .close 1 0x43b1
private theorem box27702_6_gram75_checked : box27702_6_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram74_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram75_run (by decide +kernel)

private theorem box27702_6_gram76_run : box27702_6_gram74_right.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram74_right :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram74_right

private def box27702_6_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram74_right 0 0 1 11 (141994053919898) false).map Grid.toRows)
private def box27702_6_gram76_left : Option (Grid 12) := box27702_6_gram76_leftRows.map Grid.ofRows
private theorem box27702_6_gram76_left_eq : splitChild? row27702Orientation.signs box27702_6_gram74_right 0 0 1 11 (141994053919898) false = box27702_6_gram76_left := by decide +kernel

private def box27702_6_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram74_right 0 0 1 11 (141994053919898) true).map Grid.toRows)
private def box27702_6_gram76_right : Option (Grid 12) := box27702_6_gram76_rightRows.map Grid.ofRows
private theorem box27702_6_gram76_right_eq : splitChild? row27702Orientation.signs box27702_6_gram74_right 0 0 1 11 (141994053919898) true = box27702_6_gram76_right := by decide +kernel

private theorem box27702_6_gram77_run : box27702_6_gram76_left.bind (run row27702Orientation.signs 0 0x0) = box27702_6_gram76_left :=
  run_from_zero row27702Orientation.signs 0 box27702_6_gram76_left

private def box27702_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram76_left 0 0 3 11 (-72897307007611) false).map Grid.toRows)
private def box27702_6_gram77_left : Option (Grid 12) := box27702_6_gram77_leftRows.map Grid.ofRows
private theorem box27702_6_gram77_left_eq : splitChild? row27702Orientation.signs box27702_6_gram76_left 0 0 3 11 (-72897307007611) false = box27702_6_gram77_left := by decide +kernel

private def box27702_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram76_left 0 0 3 11 (-72897307007611) true).map Grid.toRows)
private def box27702_6_gram77_right : Option (Grid 12) := box27702_6_gram77_rightRows.map Grid.ofRows
private theorem box27702_6_gram77_right_eq : splitChild? row27702Orientation.signs box27702_6_gram76_left 0 0 3 11 (-72897307007611) true = box27702_6_gram77_right := by decide +kernel

private def box27702_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram77_left.bind (run row27702Orientation.signs 5 0x4031549043b150b1b031))).map Grid.toRows)
private def box27702_6_gram78_run0 : Option (Grid 12) := box27702_6_gram78_run0Rows.map Grid.ofRows
private theorem box27702_6_gram78_run0_eq : (box27702_6_gram77_left.bind (run row27702Orientation.signs 5 0x4031549043b150b1b031)) = box27702_6_gram78_run0 := by decide +kernel

private theorem box27702_6_gram78_run : box27702_6_gram77_left.bind (run row27702Orientation.signs 5 0x4031549043b150b1b031) = box27702_6_gram78_run0 :=
  box27702_6_gram78_run0_eq

private def box27702_6_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram78_run0 0 0 1 11 (123894194262505) false).map Grid.toRows)
private def box27702_6_gram78_left : Option (Grid 12) := box27702_6_gram78_leftRows.map Grid.ofRows
private theorem box27702_6_gram78_left_eq : splitChild? row27702Orientation.signs box27702_6_gram78_run0 0 0 1 11 (123894194262505) false = box27702_6_gram78_left := by decide +kernel

private def box27702_6_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram78_run0 0 0 1 11 (123894194262505) true).map Grid.toRows)
private def box27702_6_gram78_right : Option (Grid 12) := box27702_6_gram78_rightRows.map Grid.ofRows
private theorem box27702_6_gram78_right_eq : splitChild? row27702Orientation.signs box27702_6_gram78_run0 0 0 1 11 (123894194262505) true = box27702_6_gram78_right := by decide +kernel

private def box27702_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram78_left.bind (run row27702Orientation.signs 5 0x321021b084b154b1b031))).map Grid.toRows)
private def box27702_6_gram79_run0 : Option (Grid 12) := box27702_6_gram79_run0Rows.map Grid.ofRows
private theorem box27702_6_gram79_run0_eq : (box27702_6_gram78_left.bind (run row27702Orientation.signs 5 0x321021b084b154b1b031)) = box27702_6_gram79_run0 := by decide +kernel

private theorem box27702_6_gram79_run : box27702_6_gram78_left.bind (run row27702Orientation.signs 5 0x321021b084b154b1b031) = box27702_6_gram79_run0 :=
  box27702_6_gram79_run0_eq

private def box27702_6_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram79_run0 0 0 3 11 (-86250346460192) false).map Grid.toRows)
private def box27702_6_gram79_left : Option (Grid 12) := box27702_6_gram79_leftRows.map Grid.ofRows
private theorem box27702_6_gram79_left_eq : splitChild? row27702Orientation.signs box27702_6_gram79_run0 0 0 3 11 (-86250346460192) false = box27702_6_gram79_left := by decide +kernel

private def box27702_6_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram79_run0 0 0 3 11 (-86250346460192) true).map Grid.toRows)
private def box27702_6_gram79_right : Option (Grid 12) := box27702_6_gram79_rightRows.map Grid.ofRows
private theorem box27702_6_gram79_right_eq : splitChild? row27702Orientation.signs box27702_6_gram79_run0 0 0 3 11 (-86250346460192) true = box27702_6_gram79_right := by decide +kernel

private def box27702_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram79_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a29132b0219092b69083b2638091a981b26191403210a4b881b4618464b361b38493ba535341403121b0549063b9a9b8a3b898b391b380b3b49343b150b1b031))).map Grid.toRows)
private def box27702_6_gram80_run0 : Option (Grid 12) := box27702_6_gram80_run0Rows.map Grid.ofRows
private theorem box27702_6_gram80_run0_eq : (box27702_6_gram79_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a29132b0219092b69083b2638091a981b26191403210a4b881b4618464b361b38493ba535341403121b0549063b9a9b8a3b898b391b380b3b49343b150b1b031)) = box27702_6_gram80_run0 := by decide +kernel

private def box27702_6_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram80_run0.bind (run row27702Orientation.signs 3 0xb42042a7b263))).map Grid.toRows)
private def box27702_6_gram80_run32 : Option (Grid 12) := box27702_6_gram80_run32Rows.map Grid.ofRows
private theorem box27702_6_gram80_run32_eq : (box27702_6_gram80_run0.bind (run row27702Orientation.signs 3 0xb42042a7b263)) = box27702_6_gram80_run32 := by decide +kernel

private theorem box27702_6_gram80_run : box27702_6_gram79_left.bind (run row27702Orientation.signs 35 0xb42042a7b263a29132b0219092b69083b2638091a981b26191403210a4b881b4618464b361b38493ba535341403121b0549063b9a9b8a3b898b391b380b3b49343b150b1b031) = box27702_6_gram80_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0xb42042a7b263a29132b0219092b69083b2638091a981b26191403210a4b881b4618464b361b38493ba535341403121b0549063b9a9b8a3b898b391b380b3b49343b150b1b031 box27702_6_gram80_run0_eq (box27702_6_gram80_run32_eq)

def box27702_6_gram80 : Tree 12 := .close 35 0xb42042a7b263a29132b0219092b69083b2638091a981b26191403210a4b881b4618464b361b38493ba535341403121b0549063b9a9b8a3b898b391b380b3b49343b150b1b031
private theorem box27702_6_gram80_checked : box27702_6_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram79_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram80_run (by decide +kernel)

private def box27702_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram79_right.bind (run row27702Orientation.signs 8 0x8230a4b886b38493809163b998b391b3))).map Grid.toRows)
private def box27702_6_gram81_run0 : Option (Grid 12) := box27702_6_gram81_run0Rows.map Grid.ofRows
private theorem box27702_6_gram81_run0_eq : (box27702_6_gram79_right.bind (run row27702Orientation.signs 8 0x8230a4b886b38493809163b998b391b3)) = box27702_6_gram81_run0 := by decide +kernel

private theorem box27702_6_gram81_run : box27702_6_gram79_right.bind (run row27702Orientation.signs 8 0x8230a4b886b38493809163b998b391b3) = box27702_6_gram81_run0 :=
  box27702_6_gram81_run0_eq

private def box27702_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram81_run0 0 0 1 11 (114844264433808) false).map Grid.toRows)
private def box27702_6_gram81_left : Option (Grid 12) := box27702_6_gram81_leftRows.map Grid.ofRows
private theorem box27702_6_gram81_left_eq : splitChild? row27702Orientation.signs box27702_6_gram81_run0 0 0 1 11 (114844264433808) false = box27702_6_gram81_left := by decide +kernel

private def box27702_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram81_run0 0 0 1 11 (114844264433808) true).map Grid.toRows)
private def box27702_6_gram81_right : Option (Grid 12) := box27702_6_gram81_rightRows.map Grid.ofRows
private theorem box27702_6_gram81_right_eq : splitChild? row27702Orientation.signs box27702_6_gram81_run0 0 0 1 11 (114844264433808) true = box27702_6_gram81_right := by decide +kernel

private def box27702_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram81_left.bind (run row27702Orientation.signs 32 0x804282a18291a281824121b04290b240924042a792b6a274a472a2b182b1ba81a48142b021b042a781b3b26381638091a2818261326121b09140321061b3b26381639053a2b182b121b0321061b5ba8565b38563b263534121b0321065b380b354b153b150b1b03121b0))).map Grid.toRows)
private def box27702_6_gram82_run0 : Option (Grid 12) := box27702_6_gram82_run0Rows.map Grid.ofRows
private theorem box27702_6_gram82_run0_eq : (box27702_6_gram81_left.bind (run row27702Orientation.signs 32 0x804282a18291a281824121b04290b240924042a792b6a274a472a2b182b1ba81a48142b021b042a781b3b26381638091a2818261326121b09140321061b3b26381639053a2b182b121b0321061b5ba8565b38563b263534121b0321065b380b354b153b150b1b03121b0)) = box27702_6_gram82_run0 := by decide +kernel

private def box27702_6_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram82_run0.bind (run row27702Orientation.signs 21 0x804282a18291a281824121b04290b240924042a792b6a274a472a2b182b1ba81a48142b021b042a781b3))).map Grid.toRows)
private def box27702_6_gram82_run32 : Option (Grid 12) := box27702_6_gram82_run32Rows.map Grid.ofRows
private theorem box27702_6_gram82_run32_eq : (box27702_6_gram82_run0.bind (run row27702Orientation.signs 21 0x804282a18291a281824121b04290b240924042a792b6a274a472a2b182b1ba81a48142b021b042a781b3)) = box27702_6_gram82_run32 := by decide +kernel

private theorem box27702_6_gram82_run : box27702_6_gram81_left.bind (run row27702Orientation.signs 53 0x804282a18291a281824121b04290b240924042a792b6a274a472a2b182b1ba81a48142b021b042a781b3b26381638091a2818261326121b09140321061b3b26381639053a2b182b121b0321061b5ba8565b38563b263534121b0321065b380b354b153b150b1b03121b0) = box27702_6_gram82_run32 :=
  run_from_eq row27702Orientation.signs 32 21 0x804282a18291a281824121b04290b240924042a792b6a274a472a2b182b1ba81a48142b021b042a781b3b26381638091a2818261326121b09140321061b3b26381639053a2b182b121b0321061b5ba8565b38563b263534121b0321065b380b354b153b150b1b03121b0 box27702_6_gram82_run0_eq (box27702_6_gram82_run32_eq)

def box27702_6_gram82 : Tree 12 := .close 53 0x804282a18291a281824121b04290b240924042a792b6a274a472a2b182b1ba81a48142b021b042a781b3b26381638091a2818261326121b09140321061b3b26381639053a2b182b121b0321061b5ba8565b38563b263534121b0321065b380b354b153b150b1b03121b0
private theorem box27702_6_gram82_checked : box27702_6_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram81_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram82_run (by decide +kernel)

private def box27702_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram81_right.bind (run row27702Orientation.signs 32 0x904240b192a1924142b021b0b240b420a9b842a7b263ba53a2b1534132b021b09140b263ba53905354b1b26153415410a4b8a3b8a1b5618464b391b361b3b493849384b154b143b150b140b1ba81b041b031))).map Grid.toRows)
private def box27702_6_gram83_run0 : Option (Grid 12) := box27702_6_gram83_run0Rows.map Grid.ofRows
private theorem box27702_6_gram83_run0_eq : (box27702_6_gram81_right.bind (run row27702Orientation.signs 32 0x904240b192a1924142b021b0b240b420a9b842a7b263ba53a2b1534132b021b09140b263ba53905354b1b26153415410a4b8a3b8a1b5618464b391b361b3b493849384b154b143b150b140b1ba81b041b031)) = box27702_6_gram83_run0 := by decide +kernel

private def box27702_6_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram83_run0.bind (run row27702Orientation.signs 9 0x904240b192a1924142b021b0b240b420a9b8))).map Grid.toRows)
private def box27702_6_gram83_run32 : Option (Grid 12) := box27702_6_gram83_run32Rows.map Grid.ofRows
private theorem box27702_6_gram83_run32_eq : (box27702_6_gram83_run0.bind (run row27702Orientation.signs 9 0x904240b192a1924142b021b0b240b420a9b8)) = box27702_6_gram83_run32 := by decide +kernel

private theorem box27702_6_gram83_run : box27702_6_gram81_right.bind (run row27702Orientation.signs 41 0x904240b192a1924142b021b0b240b420a9b842a7b263ba53a2b1534132b021b09140b263ba53905354b1b26153415410a4b8a3b8a1b5618464b391b361b3b493849384b154b143b150b140b1ba81b041b031) = box27702_6_gram83_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0x904240b192a1924142b021b0b240b420a9b842a7b263ba53a2b1534132b021b09140b263ba53905354b1b26153415410a4b8a3b8a1b5618464b391b361b3b493849384b154b143b150b140b1ba81b041b031 box27702_6_gram83_run0_eq (box27702_6_gram83_run32_eq)

def box27702_6_gram83 : Tree 12 := .close 41 0x904240b192a1924142b021b0b240b420a9b842a7b263ba53a2b1534132b021b09140b263ba53905354b1b26153415410a4b8a3b8a1b5618464b391b361b3b493849384b154b143b150b140b1ba81b041b031
private theorem box27702_6_gram83_checked : box27702_6_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram81_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram83_run (by decide +kernel)

def box27702_6_gram81 : Tree 12 := .split 8 0x8230a4b886b38493809163b998b391b3 1 11 (114844264433808) box27702_6_gram82 box27702_6_gram83
private theorem box27702_6_gram81_checked : box27702_6_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram79_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram81_run box27702_6_gram81_left_eq box27702_6_gram81_right_eq box27702_6_gram82_checked box27702_6_gram83_checked

def box27702_6_gram79 : Tree 12 := .split 5 0x321021b084b154b1b031 3 11 (-86250346460192) box27702_6_gram80 box27702_6_gram81
private theorem box27702_6_gram79_checked : box27702_6_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram78_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram79_run box27702_6_gram79_left_eq box27702_6_gram79_right_eq box27702_6_gram80_checked box27702_6_gram81_checked

private def box27702_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram78_right.bind (run row27702Orientation.signs 18 0xb42042a7a291a981a48121b0a9b8a1b581b4b49384939843914384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_6_gram84_run0 : Option (Grid 12) := box27702_6_gram84_run0Rows.map Grid.ofRows
private theorem box27702_6_gram84_run0_eq : (box27702_6_gram78_right.bind (run row27702Orientation.signs 18 0xb42042a7a291a981a48121b0a9b8a1b581b4b49384939843914384b143b1ba81b041b031)) = box27702_6_gram84_run0 := by decide +kernel

private theorem box27702_6_gram84_run : box27702_6_gram78_right.bind (run row27702Orientation.signs 18 0xb42042a7a291a981a48121b0a9b8a1b581b4b49384939843914384b143b1ba81b041b031) = box27702_6_gram84_run0 :=
  box27702_6_gram84_run0_eq

def box27702_6_gram84 : Tree 12 := .close 18 0xb42042a7a291a981a48121b0a9b8a1b581b4b49384939843914384b143b1ba81b041b031
private theorem box27702_6_gram84_checked : box27702_6_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram78_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram84_run (by decide +kernel)

def box27702_6_gram78 : Tree 12 := .split 5 0x4031549043b150b1b031 1 11 (123894194262505) box27702_6_gram79 box27702_6_gram84
private theorem box27702_6_gram78_checked : box27702_6_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram77_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram78_run box27702_6_gram78_left_eq box27702_6_gram78_right_eq box27702_6_gram79_checked box27702_6_gram84_checked

private def box27702_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram77_right.bind (run row27702Orientation.signs 11 0xb38686b998b3b38686b998b3b38663b8a6b586b365b3))).map Grid.toRows)
private def box27702_6_gram85_run0 : Option (Grid 12) := box27702_6_gram85_run0Rows.map Grid.ofRows
private theorem box27702_6_gram85_run0_eq : (box27702_6_gram77_right.bind (run row27702Orientation.signs 11 0xb38686b998b3b38686b998b3b38663b8a6b586b365b3)) = box27702_6_gram85_run0 := by decide +kernel

private theorem box27702_6_gram85_run : box27702_6_gram77_right.bind (run row27702Orientation.signs 11 0xb38686b998b3b38686b998b3b38663b8a6b586b365b3) = box27702_6_gram85_run0 :=
  box27702_6_gram85_run0_eq

private def box27702_6_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram85_run0 0 0 1 11 (123894194262505) false).map Grid.toRows)
private def box27702_6_gram85_left : Option (Grid 12) := box27702_6_gram85_leftRows.map Grid.ofRows
private theorem box27702_6_gram85_left_eq : splitChild? row27702Orientation.signs box27702_6_gram85_run0 0 0 1 11 (123894194262505) false = box27702_6_gram85_left := by decide +kernel

private def box27702_6_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram85_run0 0 0 1 11 (123894194262505) true).map Grid.toRows)
private def box27702_6_gram85_right : Option (Grid 12) := box27702_6_gram85_rightRows.map Grid.ofRows
private theorem box27702_6_gram85_right_eq : splitChild? row27702Orientation.signs box27702_6_gram85_run0 0 0 1 11 (123894194262505) true = box27702_6_gram85_right := by decide +kernel

private def box27702_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram85_left.bind (run row27702Orientation.signs 6 0x21b082b6b263321021b0b031))).map Grid.toRows)
private def box27702_6_gram86_run0 : Option (Grid 12) := box27702_6_gram86_run0Rows.map Grid.ofRows
private theorem box27702_6_gram86_run0_eq : (box27702_6_gram85_left.bind (run row27702Orientation.signs 6 0x21b082b6b263321021b0b031)) = box27702_6_gram86_run0 := by decide +kernel

private theorem box27702_6_gram86_run : box27702_6_gram85_left.bind (run row27702Orientation.signs 6 0x21b082b6b263321021b0b031) = box27702_6_gram86_run0 :=
  box27702_6_gram86_run0_eq

private def box27702_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram86_run0 0 0 3 11 (-63664098300349) false).map Grid.toRows)
private def box27702_6_gram86_left : Option (Grid 12) := box27702_6_gram86_leftRows.map Grid.ofRows
private theorem box27702_6_gram86_left_eq : splitChild? row27702Orientation.signs box27702_6_gram86_run0 0 0 3 11 (-63664098300349) false = box27702_6_gram86_left := by decide +kernel

private def box27702_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram86_run0 0 0 3 11 (-63664098300349) true).map Grid.toRows)
private def box27702_6_gram86_right : Option (Grid 12) := box27702_6_gram86_rightRows.map Grid.ofRows
private theorem box27702_6_gram86_right_eq : splitChild? row27702Orientation.signs box27702_6_gram86_run0 0 0 3 11 (-63664098300349) true = box27702_6_gram86_right := by decide +kernel

private def box27702_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram86_left.bind (run row27702Orientation.signs 32 0x904292414031432121b04290b240924042a792b642b39083b263a4728091a481a2818261326121b0321061b842a791b381b3b2638163a2818261326121b09140321061b39083b263a2b18091403142b021b086b963b9a4b861b5ba8598b365b391b380b384938563b26353b143b1b0313210))).map Grid.toRows)
private def box27702_6_gram87_run0 : Option (Grid 12) := box27702_6_gram87_run0Rows.map Grid.ofRows
private theorem box27702_6_gram87_run0_eq : (box27702_6_gram86_left.bind (run row27702Orientation.signs 32 0x904292414031432121b04290b240924042a792b642b39083b263a4728091a481a2818261326121b0321061b842a791b381b3b2638163a2818261326121b09140321061b39083b263a2b18091403142b021b086b963b9a4b861b5ba8598b365b391b380b384938563b26353b143b1b0313210)) = box27702_6_gram87_run0 := by decide +kernel

private def box27702_6_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram87_run0.bind (run row27702Orientation.signs 25 0x904292414031432121b04290b240924042a792b642b39083b263a4728091a481a2818261326121b0321061b842a791b381b3))).map Grid.toRows)
private def box27702_6_gram87_run32 : Option (Grid 12) := box27702_6_gram87_run32Rows.map Grid.ofRows
private theorem box27702_6_gram87_run32_eq : (box27702_6_gram87_run0.bind (run row27702Orientation.signs 25 0x904292414031432121b04290b240924042a792b642b39083b263a4728091a481a2818261326121b0321061b842a791b381b3)) = box27702_6_gram87_run32 := by decide +kernel

private theorem box27702_6_gram87_run : box27702_6_gram86_left.bind (run row27702Orientation.signs 57 0x904292414031432121b04290b240924042a792b642b39083b263a4728091a481a2818261326121b0321061b842a791b381b3b2638163a2818261326121b09140321061b39083b263a2b18091403142b021b086b963b9a4b861b5ba8598b365b391b380b384938563b26353b143b1b0313210) = box27702_6_gram87_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0x904292414031432121b04290b240924042a792b642b39083b263a4728091a481a2818261326121b0321061b842a791b381b3b2638163a2818261326121b09140321061b39083b263a2b18091403142b021b086b963b9a4b861b5ba8598b365b391b380b384938563b26353b143b1b0313210 box27702_6_gram87_run0_eq (box27702_6_gram87_run32_eq)

def box27702_6_gram87 : Tree 12 := .close 57 0x904292414031432121b04290b240924042a792b642b39083b263a4728091a481a2818261326121b0321061b842a791b381b3b2638163a2818261326121b09140321061b39083b263a2b18091403142b021b086b963b9a4b861b5ba8598b365b391b380b384938563b26353b143b1b0313210
private theorem box27702_6_gram87_checked : box27702_6_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram86_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram87_run (by decide +kernel)

private def box27702_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram86_right.bind (run row27702Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27702_6_gram88_run0 : Option (Grid 12) := box27702_6_gram88_run0Rows.map Grid.ofRows
private theorem box27702_6_gram88_run0_eq : (box27702_6_gram86_right.bind (run row27702Orientation.signs 1 0x98b3)) = box27702_6_gram88_run0 := by decide +kernel

private theorem box27702_6_gram88_run : box27702_6_gram86_right.bind (run row27702Orientation.signs 1 0x98b3) = box27702_6_gram88_run0 :=
  box27702_6_gram88_run0_eq

def box27702_6_gram88 : Tree 12 := .close 1 0x98b3
private theorem box27702_6_gram88_checked : box27702_6_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram86_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram88_run (by decide +kernel)

def box27702_6_gram86 : Tree 12 := .split 6 0x21b082b6b263321021b0b031 3 11 (-63664098300349) box27702_6_gram87 box27702_6_gram88
private theorem box27702_6_gram86_checked : box27702_6_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram85_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram86_run box27702_6_gram86_left_eq box27702_6_gram86_right_eq box27702_6_gram87_checked box27702_6_gram88_checked

private def box27702_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram85_right.bind (run row27702Orientation.signs 32 0x924121b0b2904290b2409240914042a792b69083b2638091a26142b021b09140321061b881b4618464b39083b2638091a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_6_gram89_run0 : Option (Grid 12) := box27702_6_gram89_run0Rows.map Grid.ofRows
private theorem box27702_6_gram89_run0_eq : (box27702_6_gram85_right.bind (run row27702Orientation.signs 32 0x924121b0b2904290b2409240914042a792b69083b2638091a26142b021b09140321061b881b4618464b39083b2638091a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031)) = box27702_6_gram89_run0 := by decide +kernel

private def box27702_6_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram89_run0.bind (run row27702Orientation.signs 11 0x924121b0b2904290b2409240914042a792b69083b263))).map Grid.toRows)
private def box27702_6_gram89_run32 : Option (Grid 12) := box27702_6_gram89_run32Rows.map Grid.ofRows
private theorem box27702_6_gram89_run32_eq : (box27702_6_gram89_run0.bind (run row27702Orientation.signs 11 0x924121b0b2904290b2409240914042a792b69083b263)) = box27702_6_gram89_run32 := by decide +kernel

private theorem box27702_6_gram89_run : box27702_6_gram85_right.bind (run row27702Orientation.signs 43 0x924121b0b2904290b2409240914042a792b69083b2638091a26142b021b09140321061b881b4618464b39083b2638091a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031) = box27702_6_gram89_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0x924121b0b2904290b2409240914042a792b69083b2638091a26142b021b09140321061b881b4618464b39083b2638091a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031 box27702_6_gram89_run0_eq (box27702_6_gram89_run32_eq)

def box27702_6_gram89 : Tree 12 := .close 43 0x924121b0b2904290b2409240914042a792b69083b2638091a26142b021b09140321061b881b4618464b39083b2638091a681b481b261403121b0a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031
private theorem box27702_6_gram89_checked : box27702_6_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram85_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram89_run (by decide +kernel)

def box27702_6_gram85 : Tree 12 := .split 11 0xb38686b998b3b38686b998b3b38663b8a6b586b365b3 1 11 (123894194262505) box27702_6_gram86 box27702_6_gram89
private theorem box27702_6_gram85_checked : box27702_6_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram77_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram85_run box27702_6_gram85_left_eq box27702_6_gram85_right_eq box27702_6_gram86_checked box27702_6_gram89_checked

def box27702_6_gram77 : Tree 12 := .split 0 0x0 3 11 (-72897307007611) box27702_6_gram78 box27702_6_gram85
private theorem box27702_6_gram77_checked : box27702_6_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram76_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram77_run box27702_6_gram77_left_eq box27702_6_gram77_right_eq box27702_6_gram78_checked box27702_6_gram85_checked

private def box27702_6_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram76_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_6_gram90_run0 : Option (Grid 12) := box27702_6_gram90_run0Rows.map Grid.ofRows
private theorem box27702_6_gram90_run0_eq : (box27702_6_gram76_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_6_gram90_run0 := by decide +kernel

private theorem box27702_6_gram90_run : box27702_6_gram76_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_6_gram90_run0 :=
  box27702_6_gram90_run0_eq

def box27702_6_gram90 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_6_gram90_checked : box27702_6_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram76_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram90_run (by decide +kernel)

def box27702_6_gram76 : Tree 12 := .split 0 0x0 1 11 (141994053919898) box27702_6_gram77 box27702_6_gram90
private theorem box27702_6_gram76_checked : box27702_6_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram74_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram76_run box27702_6_gram76_left_eq box27702_6_gram76_right_eq box27702_6_gram77_checked box27702_6_gram90_checked

def box27702_6_gram74 : Tree 12 := .split 7 0xa1b5b184849398b143b1ba81b041 3 11 (-99603385912772) box27702_6_gram75 box27702_6_gram76
theorem box27702_6_gram74_checked : box27702_6_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram74_run box27702_6_gram74_left_eq box27702_6_gram74_right_eq box27702_6_gram75_checked box27702_6_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
