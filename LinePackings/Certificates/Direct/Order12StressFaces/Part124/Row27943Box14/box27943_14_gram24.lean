module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27943Box14.Bounds

/-! # Gram checks for row 27943 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27943_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram0_right.bind (run row27943Orientation.signs 3 0x63b898b3b093))).map Grid.toRows)
private def box27943_14_gram24_run0 : Option (Grid 12) := box27943_14_gram24_run0Rows.map Grid.ofRows
private theorem box27943_14_gram24_run0_eq : (box27943_14_gram0_right.bind (run row27943Orientation.signs 3 0x63b898b3b093)) = box27943_14_gram24_run0 := by decide +kernel

private theorem box27943_14_gram24_run : box27943_14_gram0_right.bind (run row27943Orientation.signs 3 0x63b898b3b093) = box27943_14_gram24_run0 :=
  box27943_14_gram24_run0_eq

private def box27943_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram24_run0 0 0 1 11 (86754691486641) false).map Grid.toRows)
private def box27943_14_gram24_left : Option (Grid 12) := box27943_14_gram24_leftRows.map Grid.ofRows
private theorem box27943_14_gram24_left_eq : splitChild? row27943Orientation.signs box27943_14_gram24_run0 0 0 1 11 (86754691486641) false = box27943_14_gram24_left := by decide +kernel

private def box27943_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram24_run0 0 0 1 11 (86754691486641) true).map Grid.toRows)
private def box27943_14_gram24_right : Option (Grid 12) := box27943_14_gram24_rightRows.map Grid.ofRows
private theorem box27943_14_gram24_right_eq : splitChild? row27943Orientation.signs box27943_14_gram24_run0 0 0 1 11 (86754691486641) true = box27943_14_gram24_right := by decide +kernel

private def box27943_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram24_left.bind (run row27943Orientation.signs 1 0xb051))).map Grid.toRows)
private def box27943_14_gram25_run0 : Option (Grid 12) := box27943_14_gram25_run0Rows.map Grid.ofRows
private theorem box27943_14_gram25_run0_eq : (box27943_14_gram24_left.bind (run row27943Orientation.signs 1 0xb051)) = box27943_14_gram25_run0 := by decide +kernel

private theorem box27943_14_gram25_run : box27943_14_gram24_left.bind (run row27943Orientation.signs 1 0xb051) = box27943_14_gram25_run0 :=
  box27943_14_gram25_run0_eq

private def box27943_14_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram25_run0 0 0 3 11 (-73916127129659) false).map Grid.toRows)
private def box27943_14_gram25_left : Option (Grid 12) := box27943_14_gram25_leftRows.map Grid.ofRows
private theorem box27943_14_gram25_left_eq : splitChild? row27943Orientation.signs box27943_14_gram25_run0 0 0 3 11 (-73916127129659) false = box27943_14_gram25_left := by decide +kernel

private def box27943_14_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram25_run0 0 0 3 11 (-73916127129659) true).map Grid.toRows)
private def box27943_14_gram25_right : Option (Grid 12) := box27943_14_gram25_rightRows.map Grid.ofRows
private theorem box27943_14_gram25_right_eq : splitChild? row27943Orientation.signs box27943_14_gram25_run0 0 0 3 11 (-73916127129659) true = box27943_14_gram25_right := by decide +kernel

private def box27943_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram25_left.bind (run row27943Orientation.signs 4 0xa153a395a3b998b3))).map Grid.toRows)
private def box27943_14_gram26_run0 : Option (Grid 12) := box27943_14_gram26_run0Rows.map Grid.ofRows
private theorem box27943_14_gram26_run0_eq : (box27943_14_gram25_left.bind (run row27943Orientation.signs 4 0xa153a395a3b998b3)) = box27943_14_gram26_run0 := by decide +kernel

private theorem box27943_14_gram26_run : box27943_14_gram25_left.bind (run row27943Orientation.signs 4 0xa153a395a3b998b3) = box27943_14_gram26_run0 :=
  box27943_14_gram26_run0_eq

private def box27943_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram26_run0 0 0 1 11 (57766526872675) false).map Grid.toRows)
private def box27943_14_gram26_left : Option (Grid 12) := box27943_14_gram26_leftRows.map Grid.ofRows
private theorem box27943_14_gram26_left_eq : splitChild? row27943Orientation.signs box27943_14_gram26_run0 0 0 1 11 (57766526872675) false = box27943_14_gram26_left := by decide +kernel

private def box27943_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram26_run0 0 0 1 11 (57766526872675) true).map Grid.toRows)
private def box27943_14_gram26_right : Option (Grid 12) := box27943_14_gram26_rightRows.map Grid.ofRows
private theorem box27943_14_gram26_right_eq : splitChild? row27943Orientation.signs box27943_14_gram26_run0 0 0 1 11 (57766526872675) true = box27943_14_gram26_right := by decide +kernel

private def box27943_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram26_left.bind (run row27943Orientation.signs 1 0x61b5))).map Grid.toRows)
private def box27943_14_gram27_run0 : Option (Grid 12) := box27943_14_gram27_run0Rows.map Grid.ofRows
private theorem box27943_14_gram27_run0_eq : (box27943_14_gram26_left.bind (run row27943Orientation.signs 1 0x61b5)) = box27943_14_gram27_run0 := by decide +kernel

private theorem box27943_14_gram27_run : box27943_14_gram26_left.bind (run row27943Orientation.signs 1 0x61b5) = box27943_14_gram27_run0 :=
  box27943_14_gram27_run0_eq

private def box27943_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram27_run0 0 0 3 11 (-96485009565134) false).map Grid.toRows)
private def box27943_14_gram27_left : Option (Grid 12) := box27943_14_gram27_leftRows.map Grid.ofRows
private theorem box27943_14_gram27_left_eq : splitChild? row27943Orientation.signs box27943_14_gram27_run0 0 0 3 11 (-96485009565134) false = box27943_14_gram27_left := by decide +kernel

private def box27943_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram27_run0 0 0 3 11 (-96485009565134) true).map Grid.toRows)
private def box27943_14_gram27_right : Option (Grid 12) := box27943_14_gram27_rightRows.map Grid.ofRows
private theorem box27943_14_gram27_right_eq : splitChild? row27943Orientation.signs box27943_14_gram27_run0 0 0 3 11 (-96485009565134) true = box27943_14_gram27_right := by decide +kernel

private def box27943_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram27_left.bind (run row27943Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27943_14_gram28_run0 : Option (Grid 12) := box27943_14_gram28_run0Rows.map Grid.ofRows
private theorem box27943_14_gram28_run0_eq : (box27943_14_gram27_left.bind (run row27943Orientation.signs 1 0x98b3)) = box27943_14_gram28_run0 := by decide +kernel

private theorem box27943_14_gram28_run : box27943_14_gram27_left.bind (run row27943Orientation.signs 1 0x98b3) = box27943_14_gram28_run0 :=
  box27943_14_gram28_run0_eq

private def box27943_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram28_run0 0 0 1 11 (43272444565692) false).map Grid.toRows)
private def box27943_14_gram28_left : Option (Grid 12) := box27943_14_gram28_leftRows.map Grid.ofRows
private theorem box27943_14_gram28_left_eq : splitChild? row27943Orientation.signs box27943_14_gram28_run0 0 0 1 11 (43272444565692) false = box27943_14_gram28_left := by decide +kernel

private def box27943_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27943Orientation.signs box27943_14_gram28_run0 0 0 1 11 (43272444565692) true).map Grid.toRows)
private def box27943_14_gram28_right : Option (Grid 12) := box27943_14_gram28_rightRows.map Grid.ofRows
private theorem box27943_14_gram28_right_eq : splitChild? row27943Orientation.signs box27943_14_gram28_run0 0 0 1 11 (43272444565692) true = box27943_14_gram28_right := by decide +kernel

private def box27943_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram28_left.bind (run row27943Orientation.signs 32 0xb562b261b2312130321052a9a5b652b661b3ba9361b2a362ba5232b1b261b2319231b32121306320321063b59283a2635263a25332b1b261532121306320321063b591b363b152b132b160b1b26121b063b991b861b5968560b285b1b051b031))).map Grid.toRows)
private def box27943_14_gram29_run0 : Option (Grid 12) := box27943_14_gram29_run0Rows.map Grid.ofRows
private theorem box27943_14_gram29_run0_eq : (box27943_14_gram28_left.bind (run row27943Orientation.signs 32 0xb562b261b2312130321052a9a5b652b661b3ba9361b2a362ba5232b1b261b2319231b32121306320321063b59283a2635263a25332b1b261532121306320321063b591b363b152b132b160b1b26121b063b991b861b5968560b285b1b051b031)) = box27943_14_gram29_run0 := by decide +kernel

private def box27943_14_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram29_run0.bind (run row27943Orientation.signs 16 0xb562b261b2312130321052a9a5b652b661b3ba9361b2a362ba5232b1b261b231))).map Grid.toRows)
private def box27943_14_gram29_run32 : Option (Grid 12) := box27943_14_gram29_run32Rows.map Grid.ofRows
private theorem box27943_14_gram29_run32_eq : (box27943_14_gram29_run0.bind (run row27943Orientation.signs 16 0xb562b261b2312130321052a9a5b652b661b3ba9361b2a362ba5232b1b261b231)) = box27943_14_gram29_run32 := by decide +kernel

private theorem box27943_14_gram29_run : box27943_14_gram28_left.bind (run row27943Orientation.signs 48 0xb562b261b2312130321052a9a5b652b661b3ba9361b2a362ba5232b1b261b2319231b32121306320321063b59283a2635263a25332b1b261532121306320321063b591b363b152b132b160b1b26121b063b991b861b5968560b285b1b051b031) = box27943_14_gram29_run32 :=
  run_from_eq row27943Orientation.signs 32 16 0xb562b261b2312130321052a9a5b652b661b3ba9361b2a362ba5232b1b261b2319231b32121306320321063b59283a2635263a25332b1b261532121306320321063b591b363b152b132b160b1b26121b063b991b861b5968560b285b1b051b031 box27943_14_gram29_run0_eq (box27943_14_gram29_run32_eq)

def box27943_14_gram29 : Tree 12 := .close 48 0xb562b261b2312130321052a9a5b652b661b3ba9361b2a362ba5232b1b261b2319231b32121306320321063b59283a2635263a25332b1b261532121306320321063b591b363b152b132b160b1b26121b063b991b861b5968560b285b1b051b031
private theorem box27943_14_gram29_checked : box27943_14_gram29.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram28_left = true :=
  Tree.checkToFrom_close_eq box27943_14_gram29_run (by decide +kernel)

private def box27943_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram28_right.bind (run row27943Orientation.signs 32 0x218771a48193a76398537382a16285b182b132b1b2617621a2b032b021b0a395a095819390839853a0b2a06285b180b17681b261b051b031213053b632a67184a2b391b3ba6381638461b06150616351a031603163b991b661b59685859385b1))).map Grid.toRows)
private def box27943_14_gram30_run0 : Option (Grid 12) := box27943_14_gram30_run0Rows.map Grid.ofRows
private theorem box27943_14_gram30_run0_eq : (box27943_14_gram28_right.bind (run row27943Orientation.signs 32 0x218771a48193a76398537382a16285b182b132b1b2617621a2b032b021b0a395a095819390839853a0b2a06285b180b17681b261b051b031213053b632a67184a2b391b3ba6381638461b06150616351a031603163b991b661b59685859385b1)) = box27943_14_gram30_run0 := by decide +kernel

private def box27943_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram30_run0.bind (run row27943Orientation.signs 16 0x218771a48193a76398537382a16285b182b132b1b2617621a2b032b021b0a395))).map Grid.toRows)
private def box27943_14_gram30_run32 : Option (Grid 12) := box27943_14_gram30_run32Rows.map Grid.ofRows
private theorem box27943_14_gram30_run32_eq : (box27943_14_gram30_run0.bind (run row27943Orientation.signs 16 0x218771a48193a76398537382a16285b182b132b1b2617621a2b032b021b0a395)) = box27943_14_gram30_run32 := by decide +kernel

private theorem box27943_14_gram30_run : box27943_14_gram28_right.bind (run row27943Orientation.signs 48 0x218771a48193a76398537382a16285b182b132b1b2617621a2b032b021b0a395a095819390839853a0b2a06285b180b17681b261b051b031213053b632a67184a2b391b3ba6381638461b06150616351a031603163b991b661b59685859385b1) = box27943_14_gram30_run32 :=
  run_from_eq row27943Orientation.signs 32 16 0x218771a48193a76398537382a16285b182b132b1b2617621a2b032b021b0a395a095819390839853a0b2a06285b180b17681b261b051b031213053b632a67184a2b391b3ba6381638461b06150616351a031603163b991b661b59685859385b1 box27943_14_gram30_run0_eq (box27943_14_gram30_run32_eq)

def box27943_14_gram30 : Tree 12 := .close 48 0x218771a48193a76398537382a16285b182b132b1b2617621a2b032b021b0a395a095819390839853a0b2a06285b180b17681b261b051b031213053b632a67184a2b391b3ba6381638461b06150616351a031603163b991b661b59685859385b1
private theorem box27943_14_gram30_checked : box27943_14_gram30.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram30_run (by decide +kernel)

def box27943_14_gram28 : Tree 12 := .split 1 0x98b3 1 11 (43272444565692) box27943_14_gram29 box27943_14_gram30
private theorem box27943_14_gram28_checked : box27943_14_gram28.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram28_run box27943_14_gram28_left_eq box27943_14_gram28_right_eq box27943_14_gram29_checked box27943_14_gram30_checked

private def box27943_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram27_right.bind (run row27943Orientation.signs 9 0xb162b132b231213032102130321021b332b1))).map Grid.toRows)
private def box27943_14_gram31_run0 : Option (Grid 12) := box27943_14_gram31_run0Rows.map Grid.ofRows
private theorem box27943_14_gram31_run0_eq : (box27943_14_gram27_right.bind (run row27943Orientation.signs 9 0xb162b132b231213032102130321021b332b1)) = box27943_14_gram31_run0 := by decide +kernel

private theorem box27943_14_gram31_run : box27943_14_gram27_right.bind (run row27943Orientation.signs 9 0xb162b132b231213032102130321021b332b1) = box27943_14_gram31_run0 :=
  box27943_14_gram31_run0_eq

def box27943_14_gram31 : Tree 12 := .close 9 0xb162b132b231213032102130321021b332b1
private theorem box27943_14_gram31_checked : box27943_14_gram31.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram27_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram31_run (by decide +kernel)

def box27943_14_gram27 : Tree 12 := .split 1 0x61b5 3 11 (-96485009565134) box27943_14_gram28 box27943_14_gram31
private theorem box27943_14_gram27_checked : box27943_14_gram27.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram27_run box27943_14_gram27_left_eq box27943_14_gram27_right_eq box27943_14_gram28_checked box27943_14_gram31_checked

private def box27943_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram26_right.bind (run row27943Orientation.signs 32 0x536232615230213053b632a663b5b3655263a2b032b0321063b953b6a095b365a062b061b051a03160312130a3b963b953b632a6b365a2b39683ba6350616351603163b961b5968585b1))).map Grid.toRows)
private def box27943_14_gram32_run0 : Option (Grid 12) := box27943_14_gram32_run0Rows.map Grid.ofRows
private theorem box27943_14_gram32_run0_eq : (box27943_14_gram26_right.bind (run row27943Orientation.signs 32 0x536232615230213053b632a663b5b3655263a2b032b0321063b953b6a095b365a062b061b051a03160312130a3b963b953b632a6b365a2b39683ba6350616351603163b961b5968585b1)) = box27943_14_gram32_run0 := by decide +kernel

private def box27943_14_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram32_run0.bind (run row27943Orientation.signs 5 0x536232615230213053b6))).map Grid.toRows)
private def box27943_14_gram32_run32 : Option (Grid 12) := box27943_14_gram32_run32Rows.map Grid.ofRows
private theorem box27943_14_gram32_run32_eq : (box27943_14_gram32_run0.bind (run row27943Orientation.signs 5 0x536232615230213053b6)) = box27943_14_gram32_run32 := by decide +kernel

private theorem box27943_14_gram32_run : box27943_14_gram26_right.bind (run row27943Orientation.signs 37 0x536232615230213053b632a663b5b3655263a2b032b0321063b953b6a095b365a062b061b051a03160312130a3b963b953b632a6b365a2b39683ba6350616351603163b961b5968585b1) = box27943_14_gram32_run32 :=
  run_from_eq row27943Orientation.signs 32 5 0x536232615230213053b632a663b5b3655263a2b032b0321063b953b6a095b365a062b061b051a03160312130a3b963b953b632a6b365a2b39683ba6350616351603163b961b5968585b1 box27943_14_gram32_run0_eq (box27943_14_gram32_run32_eq)

def box27943_14_gram32 : Tree 12 := .close 37 0x536232615230213053b632a663b5b3655263a2b032b0321063b953b6a095b365a062b061b051a03160312130a3b963b953b632a6b365a2b39683ba6350616351603163b961b5968585b1
private theorem box27943_14_gram32_checked : box27943_14_gram32.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram32_run (by decide +kernel)

def box27943_14_gram26 : Tree 12 := .split 4 0xa153a395a3b998b3 1 11 (57766526872675) box27943_14_gram27 box27943_14_gram32
private theorem box27943_14_gram26_checked : box27943_14_gram26.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram25_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram26_run box27943_14_gram26_left_eq box27943_14_gram26_right_eq box27943_14_gram27_checked box27943_14_gram32_checked

private def box27943_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram25_right.bind (run row27943Orientation.signs 9 0x6320321063b560b232b1b03121b063b8b093))).map Grid.toRows)
private def box27943_14_gram33_run0 : Option (Grid 12) := box27943_14_gram33_run0Rows.map Grid.ofRows
private theorem box27943_14_gram33_run0_eq : (box27943_14_gram25_right.bind (run row27943Orientation.signs 9 0x6320321063b560b232b1b03121b063b8b093)) = box27943_14_gram33_run0 := by decide +kernel

private theorem box27943_14_gram33_run : box27943_14_gram25_right.bind (run row27943Orientation.signs 9 0x6320321063b560b232b1b03121b063b8b093) = box27943_14_gram33_run0 :=
  box27943_14_gram33_run0_eq

def box27943_14_gram33 : Tree 12 := .close 9 0x6320321063b560b232b1b03121b063b8b093
private theorem box27943_14_gram33_checked : box27943_14_gram33.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram25_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram33_run (by decide +kernel)

def box27943_14_gram25 : Tree 12 := .split 1 0xb051 3 11 (-73916127129659) box27943_14_gram26 box27943_14_gram33
private theorem box27943_14_gram25_checked : box27943_14_gram25.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram24_left = true :=
  Tree.checkToFrom_split_eq box27943_14_gram25_run box27943_14_gram25_left_eq box27943_14_gram25_right_eq box27943_14_gram26_checked box27943_14_gram33_checked

private def box27943_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27943_14_gram24_right.bind (run row27943Orientation.signs 21 0x90519031503191b8539898b685b6918681b585939683985386b185b15061635161b5b16581b561b5b185))).map Grid.toRows)
private def box27943_14_gram34_run0 : Option (Grid 12) := box27943_14_gram34_run0Rows.map Grid.ofRows
private theorem box27943_14_gram34_run0_eq : (box27943_14_gram24_right.bind (run row27943Orientation.signs 21 0x90519031503191b8539898b685b6918681b585939683985386b185b15061635161b5b16581b561b5b185)) = box27943_14_gram34_run0 := by decide +kernel

private theorem box27943_14_gram34_run : box27943_14_gram24_right.bind (run row27943Orientation.signs 21 0x90519031503191b8539898b685b6918681b585939683985386b185b15061635161b5b16581b561b5b185) = box27943_14_gram34_run0 :=
  box27943_14_gram34_run0_eq

def box27943_14_gram34 : Tree 12 := .close 21 0x90519031503191b8539898b685b6918681b585939683985386b185b15061635161b5b16581b561b5b185
private theorem box27943_14_gram34_checked : box27943_14_gram34.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box27943_14_gram34_run (by decide +kernel)

def box27943_14_gram24 : Tree 12 := .split 3 0x63b898b3b093 1 11 (86754691486641) box27943_14_gram25 box27943_14_gram34
theorem box27943_14_gram24_checked : box27943_14_gram24.checkToFrom row27943Orientation.signs (fun _ => false) box27943_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box27943_14_gram24_run box27943_14_gram24_left_eq box27943_14_gram24_right_eq box27943_14_gram25_checked box27943_14_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
