module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part125.Row27970Box11.Bounds

/-! # Gram checks for row 27970 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27970_11_gram81_run : box27970_11_gram80_left.bind (run row27970Orientation.signs 0 0x0) = box27970_11_gram80_left :=
  run_from_zero row27970Orientation.signs 0 box27970_11_gram80_left

private def box27970_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram80_left 0 0 1 11 (91592069920696) false).map Grid.toRows)
private def box27970_11_gram81_left : Option (Grid 12) := box27970_11_gram81_leftRows.map Grid.ofRows
private theorem box27970_11_gram81_left_eq : splitChild? row27970Orientation.signs box27970_11_gram80_left 0 0 1 11 (91592069920696) false = box27970_11_gram81_left := by decide +kernel

private def box27970_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram80_left 0 0 1 11 (91592069920696) true).map Grid.toRows)
private def box27970_11_gram81_right : Option (Grid 12) := box27970_11_gram81_rightRows.map Grid.ofRows
private theorem box27970_11_gram81_right_eq : splitChild? row27970Orientation.signs box27970_11_gram80_left 0 0 1 11 (91592069920696) true = box27970_11_gram81_right := by decide +kernel

private def box27970_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram81_left.bind (run row27970Orientation.signs 10 0x71b4b78171b4b274b78171b443b885b4b781b451))).map Grid.toRows)
private def box27970_11_gram82_run0 : Option (Grid 12) := box27970_11_gram82_run0Rows.map Grid.ofRows
private theorem box27970_11_gram82_run0_eq : (box27970_11_gram81_left.bind (run row27970Orientation.signs 10 0x71b4b78171b4b274b78171b443b885b4b781b451)) = box27970_11_gram82_run0 := by decide +kernel

private theorem box27970_11_gram82_run : box27970_11_gram81_left.bind (run row27970Orientation.signs 10 0x71b4b78171b4b274b78171b443b885b4b781b451) = box27970_11_gram82_run0 :=
  box27970_11_gram82_run0_eq

private def box27970_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram82_run0 0 0 3 11 (-105438220737365) false).map Grid.toRows)
private def box27970_11_gram82_left : Option (Grid 12) := box27970_11_gram82_leftRows.map Grid.ofRows
private theorem box27970_11_gram82_left_eq : splitChild? row27970Orientation.signs box27970_11_gram82_run0 0 0 3 11 (-105438220737365) false = box27970_11_gram82_left := by decide +kernel

private def box27970_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram82_run0 0 0 3 11 (-105438220737365) true).map Grid.toRows)
private def box27970_11_gram82_right : Option (Grid 12) := box27970_11_gram82_rightRows.map Grid.ofRows
private theorem box27970_11_gram82_right_eq : splitChild? row27970Orientation.signs box27970_11_gram82_run0 0 0 3 11 (-105438220737365) true = box27970_11_gram82_right := by decide +kernel

private def box27970_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram82_left.bind (run row27970Orientation.signs 3 0x63b996b498b3))).map Grid.toRows)
private def box27970_11_gram83_run0 : Option (Grid 12) := box27970_11_gram83_run0Rows.map Grid.ofRows
private theorem box27970_11_gram83_run0_eq : (box27970_11_gram82_left.bind (run row27970Orientation.signs 3 0x63b996b498b3)) = box27970_11_gram83_run0 := by decide +kernel

private theorem box27970_11_gram83_run : box27970_11_gram82_left.bind (run row27970Orientation.signs 3 0x63b996b498b3) = box27970_11_gram83_run0 :=
  box27970_11_gram83_run0_eq

private def box27970_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram83_run0 0 0 1 11 (80576053334763) false).map Grid.toRows)
private def box27970_11_gram83_left : Option (Grid 12) := box27970_11_gram83_leftRows.map Grid.ofRows
private theorem box27970_11_gram83_left_eq : splitChild? row27970Orientation.signs box27970_11_gram83_run0 0 0 1 11 (80576053334763) false = box27970_11_gram83_left := by decide +kernel

private def box27970_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram83_run0 0 0 1 11 (80576053334763) true).map Grid.toRows)
private def box27970_11_gram83_right : Option (Grid 12) := box27970_11_gram83_rightRows.map Grid.ofRows
private theorem box27970_11_gram83_right_eq : splitChild? row27970Orientation.signs box27970_11_gram83_run0 0 0 1 11 (80576053334763) true = box27970_11_gram83_right := by decide +kernel

private def box27970_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram83_left.bind (run row27970Orientation.signs 32 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a09575b4b27490835273ba53b78142b021b073b8a39575b471b480b4b27495b3968353b150b140b1b7815341b03142b091b863b471b481b3b04384b143b1b451b031))).map Grid.toRows)
private def box27970_11_gram84_run0 : Option (Grid 12) := box27970_11_gram84_run0Rows.map Grid.ofRows
private theorem box27970_11_gram84_run0_eq : (box27970_11_gram83_left.bind (run row27970Orientation.signs 32 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a09575b4b27490835273ba53b78142b021b073b8a39575b471b480b4b27495b3968353b150b140b1b7815341b03142b091b863b471b481b3b04384b143b1b451b031)) = box27970_11_gram84_run0 := by decide +kernel

private def box27970_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram84_run0.bind (run row27970Orientation.signs 32 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a095))).map Grid.toRows)
private def box27970_11_gram84_run32 : Option (Grid 12) := box27970_11_gram84_run32Rows.map Grid.ofRows
private theorem box27970_11_gram84_run32_eq : (box27970_11_gram84_run0.bind (run row27970Orientation.signs 32 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a095)) = box27970_11_gram84_run32 := by decide +kernel

private def box27970_11_gram84_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram84_run32.bind (run row27970Orientation.signs 32 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2))).map Grid.toRows)
private def box27970_11_gram84_run64 : Option (Grid 12) := box27970_11_gram84_run64Rows.map Grid.ofRows
private theorem box27970_11_gram84_run64_eq : (box27970_11_gram84_run32.bind (run row27970Orientation.signs 32 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2)) = box27970_11_gram84_run64 := by decide +kernel

private def box27970_11_gram84_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram84_run64.bind (run row27970Orientation.signs 15 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a194))).map Grid.toRows)
private def box27970_11_gram84_run96 : Option (Grid 12) := box27970_11_gram84_run96Rows.map Grid.ofRows
private theorem box27970_11_gram84_run96_eq : (box27970_11_gram84_run64.bind (run row27970Orientation.signs 15 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a194)) = box27970_11_gram84_run96 := by decide +kernel

private theorem box27970_11_gram84_run : box27970_11_gram83_left.bind (run row27970Orientation.signs 111 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a09575b4b27490835273ba53b78142b021b073b8a39575b471b480b4b27495b3968353b150b140b1b7815341b03142b091b863b471b481b3b04384b143b1b451b031) = box27970_11_gram84_run96 :=
  run_from_eq row27970Orientation.signs 32 79 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a09575b4b27490835273ba53b78142b021b073b8a39575b471b480b4b27495b3968353b150b140b1b7815341b03142b091b863b471b481b3b04384b143b1b451b031 box27970_11_gram84_run0_eq (run_from_eq row27970Orientation.signs 32 47 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a095 box27970_11_gram84_run32_eq (run_from_eq row27970Orientation.signs 32 15 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2 box27970_11_gram84_run64_eq (box27970_11_gram84_run96_eq)))

def box27970_11_gram84 : Tree 12 := .close 111 0xa86282a1a2818271a821a13021303210a8b9a3b932b9b2a692a5a1b4a1945274a253a06252b142b18271a2b092b021b094a0ba90ba403210a3b9b2a6a253a05360b2a06252b1a2b021b0ba905290ba403210a3b9b2a692a6a253a05360b2a06252b19281827152b021b0ba403210a3b9b2a6a253a06221b0ba4092303210b2a65274a253a06242b021b03210b2a65273a25352b194b021b0321060b9a09575b4b27490835273ba53b78142b021b073b8a39575b471b480b4b27495b3968353b150b140b1b7815341b03142b091b863b471b481b3b04384b143b1b451b031
private theorem box27970_11_gram84_checked : box27970_11_gram84.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram84_run (by decide +kernel)

private def box27970_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram83_right.bind (run row27970Orientation.signs 32 0xa25392b75273754197b873b8b78171b452b665b363b9a39575b495b39683908350b1b781b7415341b041403143b863b481b471b480b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram85_run0 : Option (Grid 12) := box27970_11_gram85_run0Rows.map Grid.ofRows
private theorem box27970_11_gram85_run0_eq : (box27970_11_gram83_right.bind (run row27970Orientation.signs 32 0xa25392b75273754197b873b8b78171b452b665b363b9a39575b495b39683908350b1b781b7415341b041403143b863b481b471b480b484b143b1b781b451b031)) = box27970_11_gram85_run0 := by decide +kernel

private theorem box27970_11_gram85_run : box27970_11_gram83_right.bind (run row27970Orientation.signs 32 0xa25392b75273754197b873b8b78171b452b665b363b9a39575b495b39683908350b1b781b7415341b041403143b863b481b471b480b484b143b1b781b451b031) = box27970_11_gram85_run0 :=
  box27970_11_gram85_run0_eq

private def box27970_11_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram85_run0 0 0 3 11 (-111148381475384) false).map Grid.toRows)
private def box27970_11_gram85_left : Option (Grid 12) := box27970_11_gram85_leftRows.map Grid.ofRows
private theorem box27970_11_gram85_left_eq : splitChild? row27970Orientation.signs box27970_11_gram85_run0 0 0 3 11 (-111148381475384) false = box27970_11_gram85_left := by decide +kernel

private def box27970_11_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram85_run0 0 0 3 11 (-111148381475384) true).map Grid.toRows)
private def box27970_11_gram85_right : Option (Grid 12) := box27970_11_gram85_rightRows.map Grid.ofRows
private theorem box27970_11_gram85_right_eq : splitChild? row27970Orientation.signs box27970_11_gram85_run0 0 0 3 11 (-111148381475384) true = box27970_11_gram85_right := by decide +kernel

private def box27970_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram85_left.bind (run row27970Orientation.signs 32 0x90a4a06294b094a09083a253b053a053605360b2a06265b1b261534140312190325063b960b952b692a6a39561b498b395b365b364b391b361b380b360b243b150b1b031))).map Grid.toRows)
private def box27970_11_gram86_run0 : Option (Grid 12) := box27970_11_gram86_run0Rows.map Grid.ofRows
private theorem box27970_11_gram86_run0_eq : (box27970_11_gram85_left.bind (run row27970Orientation.signs 32 0x90a4a06294b094a09083a253b053a053605360b2a06265b1b261534140312190325063b960b952b692a6a39561b498b395b365b364b391b361b380b360b243b150b1b031)) = box27970_11_gram86_run0 := by decide +kernel

private def box27970_11_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram86_run0.bind (run row27970Orientation.signs 2 0x90a4a062))).map Grid.toRows)
private def box27970_11_gram86_run32 : Option (Grid 12) := box27970_11_gram86_run32Rows.map Grid.ofRows
private theorem box27970_11_gram86_run32_eq : (box27970_11_gram86_run0.bind (run row27970Orientation.signs 2 0x90a4a062)) = box27970_11_gram86_run32 := by decide +kernel

private theorem box27970_11_gram86_run : box27970_11_gram85_left.bind (run row27970Orientation.signs 34 0x90a4a06294b094a09083a253b053a053605360b2a06265b1b261534140312190325063b960b952b692a6a39561b498b395b365b364b391b361b380b360b243b150b1b031) = box27970_11_gram86_run32 :=
  run_from_eq row27970Orientation.signs 32 2 0x90a4a06294b094a09083a253b053a053605360b2a06265b1b261534140312190325063b960b952b692a6a39561b498b395b365b364b391b361b380b360b243b150b1b031 box27970_11_gram86_run0_eq (box27970_11_gram86_run32_eq)

def box27970_11_gram86 : Tree 12 := .close 34 0x90a4a06294b094a09083a253b053a053605360b2a06265b1b261534140312190325063b960b952b692a6a39561b498b395b365b364b391b361b380b360b243b150b1b031
private theorem box27970_11_gram86_checked : box27970_11_gram86.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram85_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram86_run (by decide +kernel)

private def box27970_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram85_right.bind (run row27970Orientation.signs 32 0x81928172829182712130321032b92197b2a692a5ba53a2539281827152902190321052b692a6a39596b395b365b391839083a253925350b15341219063b997b843b852b692a6a39598b396b395b365b391b380b3b053))).map Grid.toRows)
private def box27970_11_gram87_run0 : Option (Grid 12) := box27970_11_gram87_run0Rows.map Grid.ofRows
private theorem box27970_11_gram87_run0_eq : (box27970_11_gram85_right.bind (run row27970Orientation.signs 32 0x81928172829182712130321032b92197b2a692a5ba53a2539281827152902190321052b692a6a39596b395b365b391839083a253925350b15341219063b997b843b852b692a6a39598b396b395b365b391b380b3b053)) = box27970_11_gram87_run0 := by decide +kernel

private def box27970_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram87_run0.bind (run row27970Orientation.signs 11 0x81928172829182712130321032b92197b2a692a5ba53))).map Grid.toRows)
private def box27970_11_gram87_run32 : Option (Grid 12) := box27970_11_gram87_run32Rows.map Grid.ofRows
private theorem box27970_11_gram87_run32_eq : (box27970_11_gram87_run0.bind (run row27970Orientation.signs 11 0x81928172829182712130321032b92197b2a692a5ba53)) = box27970_11_gram87_run32 := by decide +kernel

private theorem box27970_11_gram87_run : box27970_11_gram85_right.bind (run row27970Orientation.signs 43 0x81928172829182712130321032b92197b2a692a5ba53a2539281827152902190321052b692a6a39596b395b365b391839083a253925350b15341219063b997b843b852b692a6a39598b396b395b365b391b380b3b053) = box27970_11_gram87_run32 :=
  run_from_eq row27970Orientation.signs 32 11 0x81928172829182712130321032b92197b2a692a5ba53a2539281827152902190321052b692a6a39596b395b365b391839083a253925350b15341219063b997b843b852b692a6a39598b396b395b365b391b380b3b053 box27970_11_gram87_run0_eq (box27970_11_gram87_run32_eq)

def box27970_11_gram87 : Tree 12 := .close 43 0x81928172829182712130321032b92197b2a692a5ba53a2539281827152902190321052b692a6a39596b395b365b391839083a253925350b15341219063b997b843b852b692a6a39598b396b395b365b391b380b3b053
private theorem box27970_11_gram87_checked : box27970_11_gram87.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram85_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram87_run (by decide +kernel)

def box27970_11_gram85 : Tree 12 := .split 32 0xa25392b75273754197b873b8b78171b452b665b363b9a39575b495b39683908350b1b781b7415341b041403143b863b481b471b480b484b143b1b781b451b031 3 11 (-111148381475384) box27970_11_gram86 box27970_11_gram87
private theorem box27970_11_gram85_checked : box27970_11_gram85.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram85_run box27970_11_gram85_left_eq box27970_11_gram85_right_eq box27970_11_gram86_checked box27970_11_gram87_checked

def box27970_11_gram83 : Tree 12 := .split 3 0x63b996b498b3 1 11 (80576053334763) box27970_11_gram84 box27970_11_gram85
private theorem box27970_11_gram83_checked : box27970_11_gram83.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram83_run box27970_11_gram83_left_eq box27970_11_gram83_right_eq box27970_11_gram84_checked box27970_11_gram85_checked

private def box27970_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram82_right.bind (run row27970Orientation.signs 6 0xa39595b3534198b3b04343b1))).map Grid.toRows)
private def box27970_11_gram88_run0 : Option (Grid 12) := box27970_11_gram88_run0Rows.map Grid.ofRows
private theorem box27970_11_gram88_run0_eq : (box27970_11_gram82_right.bind (run row27970Orientation.signs 6 0xa39595b3534198b3b04343b1)) = box27970_11_gram88_run0 := by decide +kernel

private theorem box27970_11_gram88_run : box27970_11_gram82_right.bind (run row27970Orientation.signs 6 0xa39595b3534198b3b04343b1) = box27970_11_gram88_run0 :=
  box27970_11_gram88_run0_eq

private def box27970_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram88_run0 0 0 1 11 (80576053334763) false).map Grid.toRows)
private def box27970_11_gram88_left : Option (Grid 12) := box27970_11_gram88_leftRows.map Grid.ofRows
private theorem box27970_11_gram88_left_eq : splitChild? row27970Orientation.signs box27970_11_gram88_run0 0 0 1 11 (80576053334763) false = box27970_11_gram88_left := by decide +kernel

private def box27970_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram88_run0 0 0 1 11 (80576053334763) true).map Grid.toRows)
private def box27970_11_gram88_right : Option (Grid 12) := box27970_11_gram88_rightRows.map Grid.ofRows
private theorem box27970_11_gram88_right_eq : splitChild? row27970Orientation.signs box27970_11_gram88_run0 0 0 1 11 (80576053334763) true = box27970_11_gram88_right := by decide +kernel

private def box27970_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram88_left.bind (run row27970Orientation.signs 26 0x21b6618282b1b281827121b0b2a661b461b3a253ba4352b152b021b063b9a39596b4b27495b394b381b353b143b150b1b451b031))).map Grid.toRows)
private def box27970_11_gram89_run0 : Option (Grid 12) := box27970_11_gram89_run0Rows.map Grid.ofRows
private theorem box27970_11_gram89_run0_eq : (box27970_11_gram88_left.bind (run row27970Orientation.signs 26 0x21b6618282b1b281827121b0b2a661b461b3a253ba4352b152b021b063b9a39596b4b27495b394b381b353b143b150b1b451b031)) = box27970_11_gram89_run0 := by decide +kernel

private theorem box27970_11_gram89_run : box27970_11_gram88_left.bind (run row27970Orientation.signs 26 0x21b6618282b1b281827121b0b2a661b461b3a253ba4352b152b021b063b9a39596b4b27495b394b381b353b143b150b1b451b031) = box27970_11_gram89_run0 :=
  box27970_11_gram89_run0_eq

def box27970_11_gram89 : Tree 12 := .close 26 0x21b6618282b1b281827121b0b2a661b461b3a253ba4352b152b021b063b9a39596b4b27495b394b381b353b143b150b1b451b031
private theorem box27970_11_gram89_checked : box27970_11_gram89.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram89_run (by decide +kernel)

private def box27970_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram88_right.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a25352b1b7417541534152b042b021b0a8b963b994b891b8a39596b475b463b471b480b4b27495b394b391b381b3ba5384b153b143b142b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram90_run0 : Option (Grid 12) := box27970_11_gram90_run0Rows.map Grid.ofRows
private theorem box27970_11_gram90_run0_eq : (box27970_11_gram88_right.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a25352b1b7417541534152b042b021b0a8b963b994b891b8a39596b475b463b471b480b4b27495b394b391b381b3ba5384b153b143b142b150b140b1b781b451b031)) = box27970_11_gram90_run0 := by decide +kernel

private def box27970_11_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram90_run0.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a253))).map Grid.toRows)
private def box27970_11_gram90_run32 : Option (Grid 12) := box27970_11_gram90_run32Rows.map Grid.ofRows
private theorem box27970_11_gram90_run32_eq : (box27970_11_gram90_run0.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a253)) = box27970_11_gram90_run32 := by decide +kernel

private def box27970_11_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram90_run32.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1))).map Grid.toRows)
private def box27970_11_gram90_run64 : Option (Grid 12) := box27970_11_gram90_run64Rows.map Grid.ofRows
private theorem box27970_11_gram90_run64_eq : (box27970_11_gram90_run32.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1)) = box27970_11_gram90_run64 := by decide +kernel

private def box27970_11_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram90_run64.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b7819281))).map Grid.toRows)
private def box27970_11_gram90_run96 : Option (Grid 12) := box27970_11_gram90_run96Rows.map Grid.ofRows
private theorem box27970_11_gram90_run96_eq : (box27970_11_gram90_run64.bind (run row27970Orientation.signs 32 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b7819281)) = box27970_11_gram90_run96 := by decide +kernel

private def box27970_11_gram90_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram90_run96.bind (run row27970Orientation.signs 9 0xa274a754a7b3ba92a5927592ba62a352a742))).map Grid.toRows)
private def box27970_11_gram90_run128 : Option (Grid 12) := box27970_11_gram90_run128Rows.map Grid.ofRows
private theorem box27970_11_gram90_run128_eq : (box27970_11_gram90_run96.bind (run row27970Orientation.signs 9 0xa274a754a7b3ba92a5927592ba62a352a742)) = box27970_11_gram90_run128 := by decide +kernel

private theorem box27970_11_gram90_run : box27970_11_gram88_right.bind (run row27970Orientation.signs 137 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a25352b1b7417541534152b042b021b0a8b963b994b891b8a39596b475b463b471b480b4b27495b394b391b381b3ba5384b153b143b142b150b140b1b781b451b031) = box27970_11_gram90_run128 :=
  run_from_eq row27970Orientation.signs 32 105 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a25352b1b7417541534152b042b021b0a8b963b994b891b8a39596b475b463b471b480b4b27495b394b391b381b3ba5384b153b143b142b150b140b1b781b451b031 box27970_11_gram90_run0_eq (run_from_eq row27970Orientation.signs 32 73 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a253 box27970_11_gram90_run32_eq (run_from_eq row27970Orientation.signs 32 41 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1 box27970_11_gram90_run64_eq (run_from_eq row27970Orientation.signs 32 9 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b7819281 box27970_11_gram90_run96_eq (box27970_11_gram90_run128_eq))))

def box27970_11_gram90 : Tree 12 := .close 137 0xa274a754a7b3ba92a5927592ba62a352a74252b142b1b281a28192818271a821b72197217321ba4021303210a8b9a3b982b932b997b873b85297b2a692a5a1945274a253a05391b2a06252b142b1b78192818271972142b021b094a0ba90ba403210a3b997b8b2a692a532a571b45274a253a06252b142b1b7819281827142b021b0ba403210b2a671b4a2536053a06252b1b78152b021b03210b2a692a665b471b465b3ba53a253a053605352b1b78121b0321063b964a8b2a6a895a39596b465b4527495b385b365b364b39083ba53a25352b1b7417541534152b042b021b0a8b963b994b891b8a39596b475b463b471b480b4b27495b394b391b381b3ba5384b153b143b142b150b140b1b781b451b031
private theorem box27970_11_gram90_checked : box27970_11_gram90.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram88_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram90_run (by decide +kernel)

def box27970_11_gram88 : Tree 12 := .split 6 0xa39595b3534198b3b04343b1 1 11 (80576053334763) box27970_11_gram89 box27970_11_gram90
private theorem box27970_11_gram88_checked : box27970_11_gram88.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram88_run box27970_11_gram88_left_eq box27970_11_gram88_right_eq box27970_11_gram89_checked box27970_11_gram90_checked

def box27970_11_gram82 : Tree 12 := .split 10 0x71b4b78171b4b274b78171b443b885b4b781b451 3 11 (-105438220737365) box27970_11_gram83 box27970_11_gram88
private theorem box27970_11_gram82_checked : box27970_11_gram82.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram82_run box27970_11_gram82_left_eq box27970_11_gram82_right_eq box27970_11_gram83_checked box27970_11_gram88_checked

private def box27970_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram81_right.bind (run row27970Orientation.signs 22 0x8271754171b4b78171b4b78171b480b4b781b7415341b041403143b875b481b471b484b143b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram91_run0 : Option (Grid 12) := box27970_11_gram91_run0Rows.map Grid.ofRows
private theorem box27970_11_gram91_run0_eq : (box27970_11_gram81_right.bind (run row27970Orientation.signs 22 0x8271754171b4b78171b4b78171b480b4b781b7415341b041403143b875b481b471b484b143b1b781b451b031)) = box27970_11_gram91_run0 := by decide +kernel

private theorem box27970_11_gram91_run : box27970_11_gram81_right.bind (run row27970Orientation.signs 22 0x8271754171b4b78171b4b78171b480b4b781b7415341b041403143b875b481b471b484b143b1b781b451b031) = box27970_11_gram91_run0 :=
  box27970_11_gram91_run0_eq

private def box27970_11_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram91_run0 0 0 3 11 (-105438220737365) false).map Grid.toRows)
private def box27970_11_gram91_left : Option (Grid 12) := box27970_11_gram91_leftRows.map Grid.ofRows
private theorem box27970_11_gram91_left_eq : splitChild? row27970Orientation.signs box27970_11_gram91_run0 0 0 3 11 (-105438220737365) false = box27970_11_gram91_left := by decide +kernel

private def box27970_11_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram91_run0 0 0 3 11 (-105438220737365) true).map Grid.toRows)
private def box27970_11_gram91_right : Option (Grid 12) := box27970_11_gram91_rightRows.map Grid.ofRows
private theorem box27970_11_gram91_right_eq : splitChild? row27970Orientation.signs box27970_11_gram91_run0 0 0 3 11 (-105438220737365) true = box27970_11_gram91_right := by decide +kernel

private def box27970_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram91_left.bind (run row27970Orientation.signs 32 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a184705496b395b3a89384939683918390835273a253a1435341b0415041403163b997b873b843b85287a39596b463b498b395b385b394b352b391b380b343b150b1b031))).map Grid.toRows)
private def box27970_11_gram92_run0 : Option (Grid 12) := box27970_11_gram92_run0Rows.map Grid.ofRows
private theorem box27970_11_gram92_run0_eq : (box27970_11_gram91_left.bind (run row27970Orientation.signs 32 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a184705496b395b3a89384939683918390835273a253a1435341b0415041403163b997b873b843b85287a39596b463b498b395b385b394b352b391b380b343b150b1b031)) = box27970_11_gram92_run0 := by decide +kernel

private def box27970_11_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram92_run0.bind (run row27970Orientation.signs 32 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a1847054))).map Grid.toRows)
private def box27970_11_gram92_run32 : Option (Grid 12) := box27970_11_gram92_run32Rows.map Grid.ofRows
private theorem box27970_11_gram92_run32_eq : (box27970_11_gram92_run0.bind (run row27970Orientation.signs 32 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a1847054)) = box27970_11_gram92_run32 := by decide +kernel

private def box27970_11_gram92_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram92_run32.bind (run row27970Orientation.signs 7 0x80a3809380a2a0929072a362a062))).map Grid.toRows)
private def box27970_11_gram92_run64 : Option (Grid 12) := box27970_11_gram92_run64Rows.map Grid.ofRows
private theorem box27970_11_gram92_run64_eq : (box27970_11_gram92_run32.bind (run row27970Orientation.signs 7 0x80a3809380a2a0929072a362a062)) = box27970_11_gram92_run64 := by decide +kernel

private theorem box27970_11_gram92_run : box27970_11_gram91_left.bind (run row27970Orientation.signs 71 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a184705496b395b3a89384939683918390835273a253a1435341b0415041403163b997b873b843b85287a39596b463b498b395b385b394b352b391b380b343b150b1b031) = box27970_11_gram92_run64 :=
  run_from_eq row27970Orientation.signs 32 39 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a184705496b395b3a89384939683918390835273a253a1435341b0415041403163b997b873b843b85287a39596b463b498b395b385b394b352b391b380b343b150b1b031 box27970_11_gram92_run0_eq (run_from_eq row27970Orientation.signs 32 7 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a1847054 box27970_11_gram92_run32_eq (box27970_11_gram92_run64_eq))

def box27970_11_gram92 : Tree 12 := .close 71 0x80a3809380a2a0929072a362a062a85282917091a28192718271529021309720321060b9219792a532a581b4859390835273a2539253a89152902190327092b792a6a395a195a09580b4a184705496b395b3a89384939683918390835273a253a1435341b0415041403163b997b873b843b85287a39596b463b498b395b385b394b352b391b380b343b150b1b031
private theorem box27970_11_gram92_checked : box27970_11_gram92.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram91_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram92_run (by decide +kernel)

private def box27970_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram91_right.bind (run row27970Orientation.signs 3 0x97b898b391b3))).map Grid.toRows)
private def box27970_11_gram93_run0 : Option (Grid 12) := box27970_11_gram93_run0Rows.map Grid.ofRows
private theorem box27970_11_gram93_run0_eq : (box27970_11_gram91_right.bind (run row27970Orientation.signs 3 0x97b898b391b3)) = box27970_11_gram93_run0 := by decide +kernel

private theorem box27970_11_gram93_run : box27970_11_gram91_right.bind (run row27970Orientation.signs 3 0x97b898b391b3) = box27970_11_gram93_run0 :=
  box27970_11_gram93_run0_eq

private def box27970_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram93_run0 0 0 1 11 (102608086506629) false).map Grid.toRows)
private def box27970_11_gram93_left : Option (Grid 12) := box27970_11_gram93_leftRows.map Grid.ofRows
private theorem box27970_11_gram93_left_eq : splitChild? row27970Orientation.signs box27970_11_gram93_run0 0 0 1 11 (102608086506629) false = box27970_11_gram93_left := by decide +kernel

private def box27970_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram93_run0 0 0 1 11 (102608086506629) true).map Grid.toRows)
private def box27970_11_gram93_right : Option (Grid 12) := box27970_11_gram93_rightRows.map Grid.ofRows
private theorem box27970_11_gram93_right_eq : splitChild? row27970Orientation.signs box27970_11_gram93_run0 0 0 1 11 (102608086506629) true = box27970_11_gram93_right := by decide +kernel

private def box27970_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram93_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b873b85287a395a09596b480b470b4705495b385b3918350b1b7818271b74175415341b0418031403194b843b892b785b465b463b481b471b484b143b1b451b031))).map Grid.toRows)
private def box27970_11_gram94_run0 : Option (Grid 12) := box27970_11_gram94_run0Rows.map Grid.ofRows
private theorem box27970_11_gram94_run0_eq : (box27970_11_gram93_left.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b873b85287a395a09596b480b470b4705495b385b3918350b1b7818271b74175415341b0418031403194b843b892b785b465b463b481b471b484b143b1b451b031)) = box27970_11_gram94_run0 := by decide +kernel

private def box27970_11_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram94_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b8))).map Grid.toRows)
private def box27970_11_gram94_run32 : Option (Grid 12) := box27970_11_gram94_run32Rows.map Grid.ofRows
private theorem box27970_11_gram94_run32_eq : (box27970_11_gram94_run0.bind (run row27970Orientation.signs 32 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b8)) = box27970_11_gram94_run32 := by decide +kernel

private def box27970_11_gram94_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram94_run32.bind (run row27970Orientation.signs 2 0x321032b9))).map Grid.toRows)
private def box27970_11_gram94_run64 : Option (Grid 12) := box27970_11_gram94_run64Rows.map Grid.ofRows
private theorem box27970_11_gram94_run64_eq : (box27970_11_gram94_run32.bind (run row27970Orientation.signs 2 0x321032b9)) = box27970_11_gram94_run64 := by decide +kernel

private theorem box27970_11_gram94_run : box27970_11_gram93_left.bind (run row27970Orientation.signs 66 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b873b85287a395a09596b480b470b4705495b385b3918350b1b7818271b74175415341b0418031403194b843b892b785b465b463b481b471b484b143b1b451b031) = box27970_11_gram94_run64 :=
  run_from_eq row27970Orientation.signs 32 34 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b873b85287a395a09596b480b470b4705495b385b3918350b1b7818271b74175415341b0418031403194b843b892b785b465b463b481b471b484b143b1b451b031 box27970_11_gram94_run0_eq (run_from_eq row27970Orientation.signs 32 2 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b8 box27970_11_gram94_run32_eq (box27970_11_gram94_run64_eq))

def box27970_11_gram94 : Tree 12 := .close 66 0x321032b92197b2a692a552909270ba4021309720321032b997b85297b2a692a5a2537092a062b78192715290219092a671b490835273ba53a25392536053327063b997b873b85287a395a09596b480b470b4705495b385b3918350b1b7818271b74175415341b0418031403194b843b892b785b465b463b481b471b484b143b1b451b031
private theorem box27970_11_gram94_checked : box27970_11_gram94.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram94_run (by decide +kernel)

private def box27970_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram93_right.bind (run row27970Orientation.signs 1 0x41b5))).map Grid.toRows)
private def box27970_11_gram95_run0 : Option (Grid 12) := box27970_11_gram95_run0Rows.map Grid.ofRows
private theorem box27970_11_gram95_run0_eq : (box27970_11_gram93_right.bind (run row27970Orientation.signs 1 0x41b5)) = box27970_11_gram95_run0 := by decide +kernel

private theorem box27970_11_gram95_run : box27970_11_gram93_right.bind (run row27970Orientation.signs 1 0x41b5) = box27970_11_gram95_run0 :=
  box27970_11_gram95_run0_eq

def box27970_11_gram95 : Tree 12 := .close 1 0x41b5
private theorem box27970_11_gram95_checked : box27970_11_gram95.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram95_run (by decide +kernel)

def box27970_11_gram93 : Tree 12 := .split 3 0x97b898b391b3 1 11 (102608086506629) box27970_11_gram94 box27970_11_gram95
private theorem box27970_11_gram93_checked : box27970_11_gram93.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram91_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram93_run box27970_11_gram93_left_eq box27970_11_gram93_right_eq box27970_11_gram94_checked box27970_11_gram95_checked

def box27970_11_gram91 : Tree 12 := .split 22 0x8271754171b4b78171b4b78171b480b4b781b7415341b041403143b875b481b471b484b143b1b781b451b031 3 11 (-105438220737365) box27970_11_gram92 box27970_11_gram93
private theorem box27970_11_gram91_checked : box27970_11_gram91.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram81_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram91_run box27970_11_gram91_left_eq box27970_11_gram91_right_eq box27970_11_gram92_checked box27970_11_gram93_checked

def box27970_11_gram81 : Tree 12 := .split 0 0x0 1 11 (91592069920696) box27970_11_gram82 box27970_11_gram91
theorem box27970_11_gram81_checked : box27970_11_gram81.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram80_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram81_run box27970_11_gram81_left_eq box27970_11_gram81_right_eq box27970_11_gram82_checked box27970_11_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
