module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27690Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27690 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27690_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27690Pattern row27690Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box27690_6_start : Option (Grid 12) := box27690_6_startRows.map Grid.ofRows
private theorem box27690_6_start_eq : (some (angleStart row27690Pattern row27690Cuts (208959985835573, 209329421742506))) = box27690_6_start := by decide +kernel

private def box27690_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_start.bind (run row27690Orientation.signs 15 0x76b26351213032107586b2766185618476b273a996b764b782b7b397b184))).map Grid.toRows)
private def box27690_6_gram0_run0 : Option (Grid 12) := box27690_6_gram0_run0Rows.map Grid.ofRows
private theorem box27690_6_gram0_run0_eq : (box27690_6_start.bind (run row27690Orientation.signs 15 0x76b26351213032107586b2766185618476b273a996b764b782b7b397b184)) = box27690_6_gram0_run0 := by decide +kernel

private theorem box27690_6_gram0_run : box27690_6_start.bind (run row27690Orientation.signs 15 0x76b26351213032107586b2766185618476b273a996b764b782b7b397b184) = box27690_6_gram0_run0 :=
  box27690_6_gram0_run0_eq

private def box27690_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_6_gram0_run0 0 0 3 11 (-139581630548460) false).map Grid.toRows)
private def box27690_6_gram0_left : Option (Grid 12) := box27690_6_gram0_leftRows.map Grid.ofRows
private theorem box27690_6_gram0_left_eq : splitChild? row27690Orientation.signs box27690_6_gram0_run0 0 0 3 11 (-139581630548460) false = box27690_6_gram0_left := by decide +kernel

private def box27690_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_6_gram0_run0 0 0 3 11 (-139581630548460) true).map Grid.toRows)
private def box27690_6_gram0_right : Option (Grid 12) := box27690_6_gram0_rightRows.map Grid.ofRows
private theorem box27690_6_gram0_right_eq : splitChild? row27690Orientation.signs box27690_6_gram0_run0 0 0 3 11 (-139581630548460) true = box27690_6_gram0_right := by decide +kernel

private theorem box27690_6_gram1_run : box27690_6_gram0_left.bind (run row27690Orientation.signs 0 0x0) = box27690_6_gram0_left :=
  run_from_zero row27690Orientation.signs 0 box27690_6_gram0_left

private def box27690_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_6_gram0_left 0 0 3 11 (-174455526145483) false).map Grid.toRows)
private def box27690_6_gram1_left : Option (Grid 12) := box27690_6_gram1_leftRows.map Grid.ofRows
private theorem box27690_6_gram1_left_eq : splitChild? row27690Orientation.signs box27690_6_gram0_left 0 0 3 11 (-174455526145483) false = box27690_6_gram1_left := by decide +kernel

private def box27690_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_6_gram0_left 0 0 3 11 (-174455526145483) true).map Grid.toRows)
private def box27690_6_gram1_right : Option (Grid 12) := box27690_6_gram1_rightRows.map Grid.ofRows
private theorem box27690_6_gram1_right_eq : splitChild? row27690Orientation.signs box27690_6_gram0_left 0 0 3 11 (-174455526145483) true = box27690_6_gram1_right := by decide +kernel

private def box27690_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram1_left.bind (run row27690Orientation.signs 32 0x974343b997b873b898b743a7b39797b498b397b3b49343b9a3b873b8a4b743a7b39797b4b493a3b873b8a4b743a7b39797b4b490a4b7403143b9a4b884b743b7b49097a3b083b0738073a3b873b8))).map Grid.toRows)
private def box27690_6_gram2_run0 : Option (Grid 12) := box27690_6_gram2_run0Rows.map Grid.ofRows
private theorem box27690_6_gram2_run0_eq : (box27690_6_gram1_left.bind (run row27690Orientation.signs 32 0x974343b997b873b898b743a7b39797b498b397b3b49343b9a3b873b8a4b743a7b39797b4b493a3b873b8a4b743a7b39797b4b490a4b7403143b9a4b884b743b7b49097a3b083b0738073a3b873b8)) = box27690_6_gram2_run0 := by decide +kernel

private def box27690_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram2_run0.bind (run row27690Orientation.signs 7 0x974343b997b873b898b743a7b397))).map Grid.toRows)
private def box27690_6_gram2_run32 : Option (Grid 12) := box27690_6_gram2_run32Rows.map Grid.ofRows
private theorem box27690_6_gram2_run32_eq : (box27690_6_gram2_run0.bind (run row27690Orientation.signs 7 0x974343b997b873b898b743a7b397)) = box27690_6_gram2_run32 := by decide +kernel

private theorem box27690_6_gram2_run : box27690_6_gram1_left.bind (run row27690Orientation.signs 39 0x974343b997b873b898b743a7b39797b498b397b3b49343b9a3b873b8a4b743a7b39797b4b493a3b873b8a4b743a7b39797b4b490a4b7403143b9a4b884b743b7b49097a3b083b0738073a3b873b8) = box27690_6_gram2_run32 :=
  run_from_eq row27690Orientation.signs 32 7 0x974343b997b873b898b743a7b39797b498b397b3b49343b9a3b873b8a4b743a7b39797b4b493a3b873b8a4b743a7b39797b4b490a4b7403143b9a4b884b743b7b49097a3b083b0738073a3b873b8 box27690_6_gram2_run0_eq (box27690_6_gram2_run32_eq)

def box27690_6_gram2 : Tree 12 := .close 39 0x974343b997b873b898b743a7b39797b498b397b3b49343b9a3b873b8a4b743a7b39797b4b493a3b873b8a4b743a7b39797b4b490a4b7403143b9a4b884b743b7b49097a3b083b0738073a3b873b8
private theorem box27690_6_gram2_checked : box27690_6_gram2.checkToFrom row27690Orientation.signs (fun _ => false) box27690_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box27690_6_gram2_run (by decide +kernel)

private def box27690_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram1_right.bind (run row27690Orientation.signs 29 0x76b27062b27676a3a65376b2603163b9b27696a376a3a673a65363b9638596a3a65385ba63b954b76385637598a3b5a375a3b083b573a3b873b8))).map Grid.toRows)
private def box27690_6_gram3_run0 : Option (Grid 12) := box27690_6_gram3_run0Rows.map Grid.ofRows
private theorem box27690_6_gram3_run0_eq : (box27690_6_gram1_right.bind (run row27690Orientation.signs 29 0x76b27062b27676a3a65376b2603163b9b27696a376a3a673a65363b9638596a3a65385ba63b954b76385637598a3b5a375a3b083b573a3b873b8)) = box27690_6_gram3_run0 := by decide +kernel

private theorem box27690_6_gram3_run : box27690_6_gram1_right.bind (run row27690Orientation.signs 29 0x76b27062b27676a3a65376b2603163b9b27696a376a3a673a65363b9638596a3a65385ba63b954b76385637598a3b5a375a3b083b573a3b873b8) = box27690_6_gram3_run0 :=
  box27690_6_gram3_run0_eq

private def box27690_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_6_gram3_run0 0 0 3 11 (-157018578346972) false).map Grid.toRows)
private def box27690_6_gram3_left : Option (Grid 12) := box27690_6_gram3_leftRows.map Grid.ofRows
private theorem box27690_6_gram3_left_eq : splitChild? row27690Orientation.signs box27690_6_gram3_run0 0 0 3 11 (-157018578346972) false = box27690_6_gram3_left := by decide +kernel

private def box27690_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27690Orientation.signs box27690_6_gram3_run0 0 0 3 11 (-157018578346972) true).map Grid.toRows)
private def box27690_6_gram3_right : Option (Grid 12) := box27690_6_gram3_rightRows.map Grid.ofRows
private theorem box27690_6_gram3_right_eq : splitChild? row27690Orientation.signs box27690_6_gram3_run0 0 0 3 11 (-157018578346972) true = box27690_6_gram3_right := by decide +kernel

private def box27690_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram3_left.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b2766385709496a376a3a673b573a65376b2403185ba63b943b9a9b8a4b743a7b497b276a47597b398a397a396a376a375a3a673b573543143b9a9b8a3b873b8b49798b397b3))).map Grid.toRows)
private def box27690_6_gram4_run0 : Option (Grid 12) := box27690_6_gram4_run0Rows.map Grid.ofRows
private theorem box27690_6_gram4_run0_eq : (box27690_6_gram3_left.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b2766385709496a376a3a673b573a65376b2403185ba63b943b9a9b8a4b743a7b497b276a47597b398a397a396a376a375a3a673b573543143b9a9b8a3b873b8b49798b397b3)) = box27690_6_gram4_run0 := by decide +kernel

private def box27690_6_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram4_run0.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b27663857094))).map Grid.toRows)
private def box27690_6_gram4_run32 : Option (Grid 12) := box27690_6_gram4_run32Rows.map Grid.ofRows
private theorem box27690_6_gram4_run32_eq : (box27690_6_gram4_run0.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b27663857094)) = box27690_6_gram4_run32 := by decide +kernel

private def box27690_6_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram4_run32.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b27062))).map Grid.toRows)
private def box27690_6_gram4_run64 : Option (Grid 12) := box27690_6_gram4_run64Rows.map Grid.ofRows
private theorem box27690_6_gram4_run64_eq : (box27690_6_gram4_run32.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b27062)) = box27690_6_gram4_run64 := by decide +kernel

private def box27690_6_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram4_run64.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a5))).map Grid.toRows)
private def box27690_6_gram4_run96 : Option (Grid 12) := box27690_6_gram4_run96Rows.map Grid.ofRows
private theorem box27690_6_gram4_run96_eq : (box27690_6_gram4_run64.bind (run row27690Orientation.signs 32 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a5)) = box27690_6_gram4_run96 := by decide +kernel

private def box27690_6_gram4_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram4_run96.bind (run row27690Orientation.signs 7 0x70627042403142b0b460b2406420))).map Grid.toRows)
private def box27690_6_gram4_run128 : Option (Grid 12) := box27690_6_gram4_run128Rows.map Grid.ofRows
private theorem box27690_6_gram4_run128_eq : (box27690_6_gram4_run96.bind (run row27690Orientation.signs 7 0x70627042403142b0b460b2406420)) = box27690_6_gram4_run128 := by decide +kernel

private theorem box27690_6_gram4_run : box27690_6_gram3_left.bind (run row27690Orientation.signs 135 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b2766385709496a376a3a673b573a65376b2403185ba63b943b9a9b8a4b743a7b497b276a47597b398a397a396a376a375a3a673b573543143b9a9b8a3b873b8b49798b397b3) = box27690_6_gram4_run128 :=
  run_from_eq row27690Orientation.signs 32 103 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b2766385709496a376a3a673b573a65376b2403185ba63b943b9a9b8a4b743a7b497b276a47597b398a397a396a376a375a3a673b573543143b9a9b8a3b873b8b49798b397b3 box27690_6_gram4_run0_eq (run_from_eq row27690Orientation.signs 32 71 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b27663857094 box27690_6_gram4_run32_eq (run_from_eq row27690Orientation.signs 32 39 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b27062 box27690_6_gram4_run64_eq (run_from_eq row27690Orientation.signs 32 7 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a5 box27690_6_gram4_run96_eq (box27690_6_gram4_run128_eq))))

def box27690_6_gram4 : Tree 12 := .close 135 0x70627042403142b0b460b240642076baa6b764b742b743a7b276b07670b4b4936083b0738073b072607270627632b261403142b021b03270631086ba76ba63b943b9a6b7a4b732b743a7b27661a570b496a3b493b193a1936083b0738073a653914376b260727062403186ba76ba63b943b9a6b7a4b743a7b276638570b496a3b4936083b0738073a65376b270626031403186ba76ba63b943b9a6b7a4b743a7b27661a5638570b496a376a3b493a493a193b073a653914376b27062403186ba85ba63b9a6b743a7b2766385709496a376a3a673b573a65376b2403185ba63b943b9a9b8a4b743a7b497b276a47597b398a397a396a376a375a3a673b573543143b9a9b8a3b873b8b49798b397b3
private theorem box27690_6_gram4_checked : box27690_6_gram4.checkToFrom row27690Orientation.signs (fun _ => false) box27690_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box27690_6_gram4_run (by decide +kernel)

private def box27690_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram3_right.bind (run row27690Orientation.signs 32 0x532121305320321032b7528752b6b276827675a3507376b2706253212130321086ba76ba85ba82baa6b7a2b752b732b7b27676a3b5a375a3a673a65321b063b9a3b873b8b175b573b073))).map Grid.toRows)
private def box27690_6_gram5_run0 : Option (Grid 12) := box27690_6_gram5_run0Rows.map Grid.ofRows
private theorem box27690_6_gram5_run0_eq : (box27690_6_gram3_right.bind (run row27690Orientation.signs 32 0x532121305320321032b7528752b6b276827675a3507376b2706253212130321086ba76ba85ba82baa6b7a2b752b732b7b27676a3b5a375a3a673a65321b063b9a3b873b8b175b573b073)) = box27690_6_gram5_run0 := by decide +kernel

private def box27690_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram5_run0.bind (run row27690Orientation.signs 5 0x532121305320321032b7))).map Grid.toRows)
private def box27690_6_gram5_run32 : Option (Grid 12) := box27690_6_gram5_run32Rows.map Grid.ofRows
private theorem box27690_6_gram5_run32_eq : (box27690_6_gram5_run0.bind (run row27690Orientation.signs 5 0x532121305320321032b7)) = box27690_6_gram5_run32 := by decide +kernel

private theorem box27690_6_gram5_run : box27690_6_gram3_right.bind (run row27690Orientation.signs 37 0x532121305320321032b7528752b6b276827675a3507376b2706253212130321086ba76ba85ba82baa6b7a2b752b732b7b27676a3b5a375a3a673a65321b063b9a3b873b8b175b573b073) = box27690_6_gram5_run32 :=
  run_from_eq row27690Orientation.signs 32 5 0x532121305320321032b7528752b6b276827675a3507376b2706253212130321086ba76ba85ba82baa6b7a2b752b732b7b27676a3b5a375a3a673a65321b063b9a3b873b8b175b573b073 box27690_6_gram5_run0_eq (box27690_6_gram5_run32_eq)

def box27690_6_gram5 : Tree 12 := .close 37 0x532121305320321032b7528752b6b276827675a3507376b2706253212130321086ba76ba85ba82baa6b7a2b752b732b7b27676a3b5a375a3a673a65321b063b9a3b873b8b175b573b073
private theorem box27690_6_gram5_checked : box27690_6_gram5.checkToFrom row27690Orientation.signs (fun _ => false) box27690_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box27690_6_gram5_run (by decide +kernel)

def box27690_6_gram3 : Tree 12 := .split 29 0x76b27062b27676a3a65376b2603163b9b27696a376a3a673a65363b9638596a3a65385ba63b954b76385637598a3b5a375a3b083b573a3b873b8 3 11 (-157018578346972) box27690_6_gram4 box27690_6_gram5
private theorem box27690_6_gram3_checked : box27690_6_gram3.checkToFrom row27690Orientation.signs (fun _ => false) box27690_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box27690_6_gram3_run box27690_6_gram3_left_eq box27690_6_gram3_right_eq box27690_6_gram4_checked box27690_6_gram5_checked

def box27690_6_gram1 : Tree 12 := .split 0 0x0 3 11 (-174455526145483) box27690_6_gram2 box27690_6_gram3
private theorem box27690_6_gram1_checked : box27690_6_gram1.checkToFrom row27690Orientation.signs (fun _ => false) box27690_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box27690_6_gram1_run box27690_6_gram1_left_eq box27690_6_gram1_right_eq box27690_6_gram2_checked box27690_6_gram3_checked

private def box27690_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram0_right.bind (run row27690Orientation.signs 32 0x312032b7b27676a3a65376b2b26121303210a3b863b732b7b387b276738563856185b17576a3b5a3a65376b285ba75ba53baa3b863b7b27676b5b3a5738563856375b5a375a353ba63b9a3b8b387738575a3b583b57373b9a3b873b8))).map Grid.toRows)
private def box27690_6_gram6_run0 : Option (Grid 12) := box27690_6_gram6_run0Rows.map Grid.ofRows
private theorem box27690_6_gram6_run0_eq : (box27690_6_gram0_right.bind (run row27690Orientation.signs 32 0x312032b7b27676a3a65376b2b26121303210a3b863b732b7b387b276738563856185b17576a3b5a3a65376b285ba75ba53baa3b863b7b27676b5b3a5738563856375b5a375a353ba63b9a3b8b387738575a3b583b57373b9a3b873b8)) = box27690_6_gram6_run0 := by decide +kernel

private def box27690_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27690_6_gram6_run0.bind (run row27690Orientation.signs 14 0x312032b7b27676a3a65376b2b26121303210a3b863b732b7b387b276))).map Grid.toRows)
private def box27690_6_gram6_run32 : Option (Grid 12) := box27690_6_gram6_run32Rows.map Grid.ofRows
private theorem box27690_6_gram6_run32_eq : (box27690_6_gram6_run0.bind (run row27690Orientation.signs 14 0x312032b7b27676a3a65376b2b26121303210a3b863b732b7b387b276)) = box27690_6_gram6_run32 := by decide +kernel

private theorem box27690_6_gram6_run : box27690_6_gram0_right.bind (run row27690Orientation.signs 46 0x312032b7b27676a3a65376b2b26121303210a3b863b732b7b387b276738563856185b17576a3b5a3a65376b285ba75ba53baa3b863b7b27676b5b3a5738563856375b5a375a353ba63b9a3b8b387738575a3b583b57373b9a3b873b8) = box27690_6_gram6_run32 :=
  run_from_eq row27690Orientation.signs 32 14 0x312032b7b27676a3a65376b2b26121303210a3b863b732b7b387b276738563856185b17576a3b5a3a65376b285ba75ba53baa3b863b7b27676b5b3a5738563856375b5a375a353ba63b9a3b8b387738575a3b583b57373b9a3b873b8 box27690_6_gram6_run0_eq (box27690_6_gram6_run32_eq)

def box27690_6_gram6 : Tree 12 := .close 46 0x312032b7b27676a3a65376b2b26121303210a3b863b732b7b387b276738563856185b17576a3b5a3a65376b285ba75ba53baa3b863b7b27676b5b3a5738563856375b5a375a353ba63b9a3b8b387738575a3b583b57373b9a3b873b8
private theorem box27690_6_gram6_checked : box27690_6_gram6.checkToFrom row27690Orientation.signs (fun _ => false) box27690_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box27690_6_gram6_run (by decide +kernel)

def box27690_6_gram0 : Tree 12 := .split 15 0x76b26351213032107586b2766185618476b273a996b764b782b7b397b184 3 11 (-139581630548460) box27690_6_gram1 box27690_6_gram6
private theorem box27690_6_gram0_checked : box27690_6_gram0.checkToFrom row27690Orientation.signs (fun _ => false) box27690_6_start = true :=
  Tree.checkToFrom_split_eq box27690_6_gram0_run box27690_6_gram0_left_eq box27690_6_gram0_right_eq box27690_6_gram1_checked box27690_6_gram6_checked

def box27690_6 : CoherenceTree 12 := .box box27690_6_gram0

theorem box27690_6_checked : box27690_6.withAngles row27690Pattern row27690Orientation.signs row27690Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27690Pattern) (s := row27690Orientation.signs) (cuts := row27690Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box27690_6_gram0)
    box27690_6_start_eq box27690_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
