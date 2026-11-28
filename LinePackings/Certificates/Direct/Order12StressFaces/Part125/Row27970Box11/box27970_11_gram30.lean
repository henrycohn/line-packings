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
private def box27970_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451))).map Grid.toRows)
private def box27970_11_gram30_run0 : Option (Grid 12) := box27970_11_gram30_run0Rows.map Grid.ofRows
private theorem box27970_11_gram30_run0_eq : (box27970_11_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451)) = box27970_11_gram30_run0 := by decide +kernel

private theorem box27970_11_gram30_run : box27970_11_gram12_right.bind (run row27970Orientation.signs 2 0xb781b451) = box27970_11_gram30_run0 :=
  box27970_11_gram30_run0_eq

private def box27970_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram30_run0 0 0 3 11 (-139699185165479) false).map Grid.toRows)
private def box27970_11_gram30_left : Option (Grid 12) := box27970_11_gram30_leftRows.map Grid.ofRows
private theorem box27970_11_gram30_left_eq : splitChild? row27970Orientation.signs box27970_11_gram30_run0 0 0 3 11 (-139699185165479) false = box27970_11_gram30_left := by decide +kernel

private def box27970_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram30_run0 0 0 3 11 (-139699185165479) true).map Grid.toRows)
private def box27970_11_gram30_right : Option (Grid 12) := box27970_11_gram30_rightRows.map Grid.ofRows
private theorem box27970_11_gram30_right_eq : splitChild? row27970Orientation.signs box27970_11_gram30_run0 0 0 3 11 (-139699185165479) true = box27970_11_gram30_right := by decide +kernel

private def box27970_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram30_left.bind (run row27970Orientation.signs 32 0xa25321305273325061b390836083b2735273325073b852b675b465b3527350b1b7819781803163b9a39575b498b3819396839183b083b341534163b943b863b498b391b343b180919681b34197b873b843b861b498b391b361b343b1b031))).map Grid.toRows)
private def box27970_11_gram31_run0 : Option (Grid 12) := box27970_11_gram31_run0Rows.map Grid.ofRows
private theorem box27970_11_gram31_run0_eq : (box27970_11_gram30_left.bind (run row27970Orientation.signs 32 0xa25321305273325061b390836083b2735273325073b852b675b465b3527350b1b7819781803163b9a39575b498b3819396839183b083b341534163b943b863b498b391b343b180919681b34197b873b843b861b498b391b361b343b1b031)) = box27970_11_gram31_run0 := by decide +kernel

private def box27970_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram31_run0.bind (run row27970Orientation.signs 15 0xa25321305273325061b390836083b2735273325073b852b675b465b35273))).map Grid.toRows)
private def box27970_11_gram31_run32 : Option (Grid 12) := box27970_11_gram31_run32Rows.map Grid.ofRows
private theorem box27970_11_gram31_run32_eq : (box27970_11_gram31_run0.bind (run row27970Orientation.signs 15 0xa25321305273325061b390836083b2735273325073b852b675b465b35273)) = box27970_11_gram31_run32 := by decide +kernel

private theorem box27970_11_gram31_run : box27970_11_gram30_left.bind (run row27970Orientation.signs 47 0xa25321305273325061b390836083b2735273325073b852b675b465b3527350b1b7819781803163b9a39575b498b3819396839183b083b341534163b943b863b498b391b343b180919681b34197b873b843b861b498b391b361b343b1b031) = box27970_11_gram31_run32 :=
  run_from_eq row27970Orientation.signs 32 15 0xa25321305273325061b390836083b2735273325073b852b675b465b3527350b1b7819781803163b9a39575b498b3819396839183b083b341534163b943b863b498b391b343b180919681b34197b873b843b861b498b391b361b343b1b031 box27970_11_gram31_run0_eq (box27970_11_gram31_run32_eq)

private def box27970_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram31_run32 0 0 1 11 (67068141600148) false).map Grid.toRows)
private def box27970_11_gram31_left : Option (Grid 12) := box27970_11_gram31_leftRows.map Grid.ofRows
private theorem box27970_11_gram31_left_eq : splitChild? row27970Orientation.signs box27970_11_gram31_run32 0 0 1 11 (67068141600148) false = box27970_11_gram31_left := by decide +kernel

private def box27970_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram31_run32 0 0 1 11 (67068141600148) true).map Grid.toRows)
private def box27970_11_gram31_right : Option (Grid 12) := box27970_11_gram31_rightRows.map Grid.ofRows
private theorem box27970_11_gram31_right_eq : splitChild? row27970Orientation.signs box27970_11_gram31_run32 0 0 1 11 (67068141600148) true = box27970_11_gram31_right := by decide +kernel

private def box27970_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram31_left.bind (run row27970Orientation.signs 32 0x90a49083a062a2b140b1b26194b021b0ba9021909250ba4060b952b692a6a19498b396b365b391b380b39683b0835273a253a05360b2a06292818271b261b3415341403194b0325043b892b763b461b4527360b275b184b164b143b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram32_run0 : Option (Grid 12) := box27970_11_gram32_run0Rows.map Grid.ofRows
private theorem box27970_11_gram32_run0_eq : (box27970_11_gram31_left.bind (run row27970Orientation.signs 32 0x90a49083a062a2b140b1b26194b021b0ba9021909250ba4060b952b692a6a19498b396b365b391b380b39683b0835273a253a05360b2a06292818271b261b3415341403194b0325043b892b763b461b4527360b275b184b164b143b150b140b1b781b451b031)) = box27970_11_gram32_run0 := by decide +kernel

private def box27970_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram32_run0.bind (run row27970Orientation.signs 19 0x90a49083a062a2b140b1b26194b021b0ba9021909250ba4060b952b692a6a19498b396b365b3))).map Grid.toRows)
private def box27970_11_gram32_run32 : Option (Grid 12) := box27970_11_gram32_run32Rows.map Grid.ofRows
private theorem box27970_11_gram32_run32_eq : (box27970_11_gram32_run0.bind (run row27970Orientation.signs 19 0x90a49083a062a2b140b1b26194b021b0ba9021909250ba4060b952b692a6a19498b396b365b3)) = box27970_11_gram32_run32 := by decide +kernel

private theorem box27970_11_gram32_run : box27970_11_gram31_left.bind (run row27970Orientation.signs 51 0x90a49083a062a2b140b1b26194b021b0ba9021909250ba4060b952b692a6a19498b396b365b391b380b39683b0835273a253a05360b2a06292818271b261b3415341403194b0325043b892b763b461b4527360b275b184b164b143b150b140b1b781b451b031) = box27970_11_gram32_run32 :=
  run_from_eq row27970Orientation.signs 32 19 0x90a49083a062a2b140b1b26194b021b0ba9021909250ba4060b952b692a6a19498b396b365b391b380b39683b0835273a253a05360b2a06292818271b261b3415341403194b0325043b892b763b461b4527360b275b184b164b143b150b140b1b781b451b031 box27970_11_gram32_run0_eq (box27970_11_gram32_run32_eq)

def box27970_11_gram32 : Tree 12 := .close 51 0x90a49083a062a2b140b1b26194b021b0ba9021909250ba4060b952b692a6a19498b396b365b391b380b39683b0835273a253a05360b2a06292818271b261b3415341403194b0325043b892b763b461b4527360b275b184b164b143b150b140b1b781b451b031
private theorem box27970_11_gram32_checked : box27970_11_gram32.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram32_run (by decide +kernel)

private def box27970_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram31_right.bind (run row27970Orientation.signs 1 0xb031))).map Grid.toRows)
private def box27970_11_gram33_run0 : Option (Grid 12) := box27970_11_gram33_run0Rows.map Grid.ofRows
private theorem box27970_11_gram33_run0_eq : (box27970_11_gram31_right.bind (run row27970Orientation.signs 1 0xb031)) = box27970_11_gram33_run0 := by decide +kernel

private theorem box27970_11_gram33_run : box27970_11_gram31_right.bind (run row27970Orientation.signs 1 0xb031) = box27970_11_gram33_run0 :=
  box27970_11_gram33_run0_eq

def box27970_11_gram33 : Tree 12 := .close 1 0xb031
private theorem box27970_11_gram33_checked : box27970_11_gram33.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram33_run (by decide +kernel)

def box27970_11_gram31 : Tree 12 := .split 47 0xa25321305273325061b390836083b2735273325073b852b675b465b3527350b1b7819781803163b9a39575b498b3819396839183b083b341534163b943b863b498b391b343b180919681b34197b873b843b861b498b391b361b343b1b031 1 11 (67068141600148) box27970_11_gram32 box27970_11_gram33
private theorem box27970_11_gram31_checked : box27970_11_gram31.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram31_run box27970_11_gram31_left_eq box27970_11_gram31_right_eq box27970_11_gram32_checked box27970_11_gram33_checked

private def box27970_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram30_right.bind (run row27970Orientation.signs 3 0xa89363b998b3))).map Grid.toRows)
private def box27970_11_gram34_run0 : Option (Grid 12) := box27970_11_gram34_run0Rows.map Grid.ofRows
private theorem box27970_11_gram34_run0_eq : (box27970_11_gram30_right.bind (run row27970Orientation.signs 3 0xa89363b998b3)) = box27970_11_gram34_run0 := by decide +kernel

private theorem box27970_11_gram34_run : box27970_11_gram30_right.bind (run row27970Orientation.signs 3 0xa89363b998b3) = box27970_11_gram34_run0 :=
  box27970_11_gram34_run0_eq

private def box27970_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram34_run0 0 0 1 11 (67068141600148) false).map Grid.toRows)
private def box27970_11_gram34_left : Option (Grid 12) := box27970_11_gram34_leftRows.map Grid.ofRows
private theorem box27970_11_gram34_left_eq : splitChild? row27970Orientation.signs box27970_11_gram34_run0 0 0 1 11 (67068141600148) false = box27970_11_gram34_left := by decide +kernel

private def box27970_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram34_run0 0 0 1 11 (67068141600148) true).map Grid.toRows)
private def box27970_11_gram34_right : Option (Grid 12) := box27970_11_gram34_rightRows.map Grid.ofRows
private theorem box27970_11_gram34_right_eq : splitChild? row27970Orientation.signs box27970_11_gram34_run0 0 0 1 11 (67068141600148) true = box27970_11_gram34_right := by decide +kernel

private def box27970_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram34_left.bind (run row27970Orientation.signs 4 0x968363b443b1b451))).map Grid.toRows)
private def box27970_11_gram35_run0 : Option (Grid 12) := box27970_11_gram35_run0Rows.map Grid.ofRows
private theorem box27970_11_gram35_run0_eq : (box27970_11_gram34_left.bind (run row27970Orientation.signs 4 0x968363b443b1b451)) = box27970_11_gram35_run0 := by decide +kernel

private theorem box27970_11_gram35_run : box27970_11_gram34_left.bind (run row27970Orientation.signs 4 0x968363b443b1b451) = box27970_11_gram35_run0 :=
  box27970_11_gram35_run0_eq

private def box27970_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram35_run0 0 0 3 11 (-128278863689441) false).map Grid.toRows)
private def box27970_11_gram35_left : Option (Grid 12) := box27970_11_gram35_leftRows.map Grid.ofRows
private theorem box27970_11_gram35_left_eq : splitChild? row27970Orientation.signs box27970_11_gram35_run0 0 0 3 11 (-128278863689441) false = box27970_11_gram35_left := by decide +kernel

private def box27970_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram35_run0 0 0 3 11 (-128278863689441) true).map Grid.toRows)
private def box27970_11_gram35_right : Option (Grid 12) := box27970_11_gram35_rightRows.map Grid.ofRows
private theorem box27970_11_gram35_right_eq : splitChild? row27970Orientation.signs box27970_11_gram35_run0 0 0 3 11 (-128278863689441) true = box27970_11_gram35_right := by decide +kernel

private def box27970_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram35_left.bind (run row27970Orientation.signs 21 0xa3b952b685b465b3b083ba6384b18091827163b98593819396839183534163b943b863b498b391b343b1))).map Grid.toRows)
private def box27970_11_gram36_run0 : Option (Grid 12) := box27970_11_gram36_run0Rows.map Grid.ofRows
private theorem box27970_11_gram36_run0_eq : (box27970_11_gram35_left.bind (run row27970Orientation.signs 21 0xa3b952b685b465b3b083ba6384b18091827163b98593819396839183534163b943b863b498b391b343b1)) = box27970_11_gram36_run0 := by decide +kernel

private theorem box27970_11_gram36_run : box27970_11_gram35_left.bind (run row27970Orientation.signs 21 0xa3b952b685b465b3b083ba6384b18091827163b98593819396839183534163b943b863b498b391b343b1) = box27970_11_gram36_run0 :=
  box27970_11_gram36_run0_eq

private def box27970_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram36_run0 0 0 1 11 (60139446400973) false).map Grid.toRows)
private def box27970_11_gram36_left : Option (Grid 12) := box27970_11_gram36_leftRows.map Grid.ofRows
private theorem box27970_11_gram36_left_eq : splitChild? row27970Orientation.signs box27970_11_gram36_run0 0 0 1 11 (60139446400973) false = box27970_11_gram36_left := by decide +kernel

private def box27970_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram36_run0 0 0 1 11 (60139446400973) true).map Grid.toRows)
private def box27970_11_gram36_right : Option (Grid 12) := box27970_11_gram36_rightRows.map Grid.ofRows
private theorem box27970_11_gram36_right_eq : splitChild? row27970Orientation.signs box27970_11_gram36_run0 0 0 1 11 (60139446400973) true = box27970_11_gram36_right := by decide +kernel

private def box27970_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram36_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b0ba90a253a05360b2a062b26121b0a3b961b45273ba63a25360b264b1b26132502130a3b960b952b665b361b35273ba6394b0325063b973b852b665b39683908353414310528775b463b461b480b443b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram37_run0 : Option (Grid 12) := box27970_11_gram37_run0Rows.map Grid.ofRows
private theorem box27970_11_gram37_run0_eq : (box27970_11_gram36_left.bind (run row27970Orientation.signs 32 0x90a4a062a2b0ba90a253a05360b2a062b26121b0a3b961b45273ba63a25360b264b1b26132502130a3b960b952b665b361b35273ba6394b0325063b973b852b665b39683908353414310528775b463b461b480b443b150b140b1b781b451b031)) = box27970_11_gram37_run0 := by decide +kernel

private def box27970_11_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram37_run0.bind (run row27970Orientation.signs 16 0x90a4a062a2b0ba90a253a05360b2a062b26121b0a3b961b45273ba63a25360b2))).map Grid.toRows)
private def box27970_11_gram37_run32 : Option (Grid 12) := box27970_11_gram37_run32Rows.map Grid.ofRows
private theorem box27970_11_gram37_run32_eq : (box27970_11_gram37_run0.bind (run row27970Orientation.signs 16 0x90a4a062a2b0ba90a253a05360b2a062b26121b0a3b961b45273ba63a25360b2)) = box27970_11_gram37_run32 := by decide +kernel

private theorem box27970_11_gram37_run : box27970_11_gram36_left.bind (run row27970Orientation.signs 48 0x90a4a062a2b0ba90a253a05360b2a062b26121b0a3b961b45273ba63a25360b264b1b26132502130a3b960b952b665b361b35273ba6394b0325063b973b852b665b39683908353414310528775b463b461b480b443b150b140b1b781b451b031) = box27970_11_gram37_run32 :=
  run_from_eq row27970Orientation.signs 32 16 0x90a4a062a2b0ba90a253a05360b2a062b26121b0a3b961b45273ba63a25360b264b1b26132502130a3b960b952b665b361b35273ba6394b0325063b973b852b665b39683908353414310528775b463b461b480b443b150b140b1b781b451b031 box27970_11_gram37_run0_eq (box27970_11_gram37_run32_eq)

def box27970_11_gram37 : Tree 12 := .close 48 0x90a4a062a2b0ba90a253a05360b2a062b26121b0a3b961b45273ba63a25360b264b1b26132502130a3b960b952b665b361b35273ba6394b0325063b973b852b665b39683908353414310528775b463b461b480b443b150b140b1b781b451b031
private theorem box27970_11_gram37_checked : box27970_11_gram37.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram36_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram37_run (by decide +kernel)

private def box27970_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram36_right.bind (run row27970Orientation.signs 32 0x40a990a4a062a281827194b021909250923060b952b692a671b4a19496b365b38193968390835273a863a25360b250b140b1b261534194b0325073b843b85287a89575b463b461b491b361b380b3b083908385b143b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram38_run0 : Option (Grid 12) := box27970_11_gram38_run0Rows.map Grid.ofRows
private theorem box27970_11_gram38_run0_eq : (box27970_11_gram36_right.bind (run row27970Orientation.signs 32 0x40a990a4a062a281827194b021909250923060b952b692a671b4a19496b365b38193968390835273a863a25360b250b140b1b261534194b0325073b843b85287a89575b463b461b491b361b380b3b083908385b143b180b150b140b1b781b451b031)) = box27970_11_gram38_run0 := by decide +kernel

private def box27970_11_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram38_run0.bind (run row27970Orientation.signs 17 0x40a990a4a062a281827194b021909250923060b952b692a671b4a19496b365b38193))).map Grid.toRows)
private def box27970_11_gram38_run32 : Option (Grid 12) := box27970_11_gram38_run32Rows.map Grid.ofRows
private theorem box27970_11_gram38_run32_eq : (box27970_11_gram38_run0.bind (run row27970Orientation.signs 17 0x40a990a4a062a281827194b021909250923060b952b692a671b4a19496b365b38193)) = box27970_11_gram38_run32 := by decide +kernel

private theorem box27970_11_gram38_run : box27970_11_gram36_right.bind (run row27970Orientation.signs 49 0x40a990a4a062a281827194b021909250923060b952b692a671b4a19496b365b38193968390835273a863a25360b250b140b1b261534194b0325073b843b85287a89575b463b461b491b361b380b3b083908385b143b180b150b140b1b781b451b031) = box27970_11_gram38_run32 :=
  run_from_eq row27970Orientation.signs 32 17 0x40a990a4a062a281827194b021909250923060b952b692a671b4a19496b365b38193968390835273a863a25360b250b140b1b261534194b0325073b843b85287a89575b463b461b491b361b380b3b083908385b143b180b150b140b1b781b451b031 box27970_11_gram38_run0_eq (box27970_11_gram38_run32_eq)

def box27970_11_gram38 : Tree 12 := .close 49 0x40a990a4a062a281827194b021909250923060b952b692a671b4a19496b365b38193968390835273a863a25360b250b140b1b261534194b0325073b843b85287a89575b463b461b491b361b380b3b083908385b143b180b150b140b1b781b451b031
private theorem box27970_11_gram38_checked : box27970_11_gram38.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram36_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram38_run (by decide +kernel)

def box27970_11_gram36 : Tree 12 := .split 21 0xa3b952b685b465b3b083ba6384b18091827163b98593819396839183534163b943b863b498b391b343b1 1 11 (60139446400973) box27970_11_gram37 box27970_11_gram38
private theorem box27970_11_gram36_checked : box27970_11_gram36.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram35_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram36_run box27970_11_gram36_left_eq box27970_11_gram36_right_eq box27970_11_gram37_checked box27970_11_gram38_checked

private def box27970_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram35_right.bind (run row27970Orientation.signs 16 0xa3958593534161b343b163b943b89683b08384b1809163b498b391b381b343b1))).map Grid.toRows)
private def box27970_11_gram39_run0 : Option (Grid 12) := box27970_11_gram39_run0Rows.map Grid.ofRows
private theorem box27970_11_gram39_run0_eq : (box27970_11_gram35_right.bind (run row27970Orientation.signs 16 0xa3958593534161b343b163b943b89683b08384b1809163b498b391b381b343b1)) = box27970_11_gram39_run0 := by decide +kernel

private theorem box27970_11_gram39_run : box27970_11_gram35_right.bind (run row27970Orientation.signs 16 0xa3958593534161b343b163b943b89683b08384b1809163b498b391b381b343b1) = box27970_11_gram39_run0 :=
  box27970_11_gram39_run0_eq

private def box27970_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram39_run0 0 0 1 11 (60139446400973) false).map Grid.toRows)
private def box27970_11_gram39_left : Option (Grid 12) := box27970_11_gram39_leftRows.map Grid.ofRows
private theorem box27970_11_gram39_left_eq : splitChild? row27970Orientation.signs box27970_11_gram39_run0 0 0 1 11 (60139446400973) false = box27970_11_gram39_left := by decide +kernel

private def box27970_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram39_run0 0 0 1 11 (60139446400973) true).map Grid.toRows)
private def box27970_11_gram39_right : Option (Grid 12) := box27970_11_gram39_rightRows.map Grid.ofRows
private theorem box27970_11_gram39_right_eq : splitChild? row27970Orientation.signs box27970_11_gram39_run0 0 0 1 11 (60139446400973) true = box27970_11_gram39_right := by decide +kernel

private def box27970_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram39_left.bind (run row27970Orientation.signs 26 0x40a9a0b6ba749083607276b180b170b1b78194b0a740a09571b461b470b495b381b3908364b153b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram40_run0 : Option (Grid 12) := box27970_11_gram40_run0Rows.map Grid.ofRows
private theorem box27970_11_gram40_run0_eq : (box27970_11_gram39_left.bind (run row27970Orientation.signs 26 0x40a9a0b6ba749083607276b180b170b1b78194b0a740a09571b461b470b495b381b3908364b153b180b150b140b1b781b451b031)) = box27970_11_gram40_run0 := by decide +kernel

private theorem box27970_11_gram40_run : box27970_11_gram39_left.bind (run row27970Orientation.signs 26 0x40a9a0b6ba749083607276b180b170b1b78194b0a740a09571b461b470b495b381b3908364b153b180b150b140b1b781b451b031) = box27970_11_gram40_run0 :=
  box27970_11_gram40_run0_eq

def box27970_11_gram40 : Tree 12 := .close 26 0x40a9a0b6ba749083607276b180b170b1b78194b0a740a09571b461b470b495b381b3908364b153b180b150b140b1b781b451b031
private theorem box27970_11_gram40_checked : box27970_11_gram40.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram40_run (by decide +kernel)

private def box27970_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram39_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b261534194b091b021b03270a740a3b963b973b85287a09596b475b471b461b470b4b27494b381b361b39083a053ba4385b164b143b142b180b150b140b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram41_run0 : Option (Grid 12) := box27970_11_gram41_run0Rows.map Grid.ofRows
private theorem box27970_11_gram41_run0_eq : (box27970_11_gram39_right.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b261534194b091b021b03270a740a3b963b973b85287a09596b475b471b461b470b4b27494b381b361b39083a053ba4385b164b143b142b180b150b140b1b781b451b031)) = box27970_11_gram41_run0 := by decide +kernel

private def box27970_11_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram41_run0.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b2615341))).map Grid.toRows)
private def box27970_11_gram41_run32 : Option (Grid 12) := box27970_11_gram41_run32Rows.map Grid.ofRows
private theorem box27970_11_gram41_run32_eq : (box27970_11_gram41_run0.bind (run row27970Orientation.signs 32 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b2615341)) = box27970_11_gram41_run32 := by decide +kernel

private def box27970_11_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram41_run32.bind (run row27970Orientation.signs 9 0x90a4a06294b0a2b0b2a6ba74ba939083a253))).map Grid.toRows)
private def box27970_11_gram41_run64 : Option (Grid 12) := box27970_11_gram41_run64Rows.map Grid.ofRows
private theorem box27970_11_gram41_run64_eq : (box27970_11_gram41_run32.bind (run row27970Orientation.signs 9 0x90a4a06294b0a2b0b2a6ba74ba939083a253)) = box27970_11_gram41_run64 := by decide +kernel

private theorem box27970_11_gram41_run : box27970_11_gram39_right.bind (run row27970Orientation.signs 73 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b261534194b091b021b03270a740a3b963b973b85287a09596b475b471b461b470b4b27494b381b361b39083a053ba4385b164b143b142b180b150b140b1b781b451b031) = box27970_11_gram41_run64 :=
  run_from_eq row27970Orientation.signs 32 41 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b261534194b091b021b03270a740a3b963b973b85287a09596b475b471b461b470b4b27494b381b361b39083a053ba4385b164b143b142b180b150b140b1b781b451b031 box27970_11_gram41_run0_eq (run_from_eq row27970Orientation.signs 32 9 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b2615341 box27970_11_gram41_run32_eq (box27970_11_gram41_run64_eq))

def box27970_11_gram41 : Tree 12 := .close 73 0x90a4a06294b0a2b0b2a6ba74ba939083a253a05360b2a062a791b7819781b26121b0327060b973b8a39596b471b461b480b470b497a4a19495b391b361b35273a25360b284b164b153b152b1b781b261534194b091b021b03270a740a3b963b973b85287a09596b475b471b461b470b4b27494b381b361b39083a053ba4385b164b143b142b180b150b140b1b781b451b031
private theorem box27970_11_gram41_checked : box27970_11_gram41.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram41_run (by decide +kernel)

def box27970_11_gram39 : Tree 12 := .split 16 0xa3958593534161b343b163b943b89683b08384b1809163b498b391b381b343b1 1 11 (60139446400973) box27970_11_gram40 box27970_11_gram41
private theorem box27970_11_gram39_checked : box27970_11_gram39.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram35_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram39_run box27970_11_gram39_left_eq box27970_11_gram39_right_eq box27970_11_gram40_checked box27970_11_gram41_checked

def box27970_11_gram35 : Tree 12 := .split 4 0x968363b443b1b451 3 11 (-128278863689441) box27970_11_gram36 box27970_11_gram39
private theorem box27970_11_gram35_checked : box27970_11_gram35.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram35_run box27970_11_gram35_left_eq box27970_11_gram35_right_eq box27970_11_gram36_checked box27970_11_gram39_checked

private def box27970_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram34_right.bind (run row27970Orientation.signs 25 0xb083527363b9a39575b461b480b49683b08364b1b78182715341403173b843b863b471b480b461b384b143b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram42_run0 : Option (Grid 12) := box27970_11_gram42_run0Rows.map Grid.ofRows
private theorem box27970_11_gram42_run0_eq : (box27970_11_gram34_right.bind (run row27970Orientation.signs 25 0xb083527363b9a39575b461b480b49683b08364b1b78182715341403173b843b863b471b480b461b384b143b1b781b451b031)) = box27970_11_gram42_run0 := by decide +kernel

private theorem box27970_11_gram42_run : box27970_11_gram34_right.bind (run row27970Orientation.signs 25 0xb083527363b9a39575b461b480b49683b08364b1b78182715341403173b843b863b471b480b461b384b143b1b781b451b031) = box27970_11_gram42_run0 :=
  box27970_11_gram42_run0_eq

private def box27970_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram42_run0 0 0 3 11 (-128278863689441) false).map Grid.toRows)
private def box27970_11_gram42_left : Option (Grid 12) := box27970_11_gram42_leftRows.map Grid.ofRows
private theorem box27970_11_gram42_left_eq : splitChild? row27970Orientation.signs box27970_11_gram42_run0 0 0 3 11 (-128278863689441) false = box27970_11_gram42_left := by decide +kernel

private def box27970_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram42_run0 0 0 3 11 (-128278863689441) true).map Grid.toRows)
private def box27970_11_gram42_right : Option (Grid 12) := box27970_11_gram42_rightRows.map Grid.ofRows
private theorem box27970_11_gram42_right_eq : splitChild? row27970Orientation.signs box27970_11_gram42_run0 0 0 3 11 (-128278863689441) true = box27970_11_gram42_right := by decide +kernel

private def box27970_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b365b38593918390835273a863a25360b250b196815341403194b0325063b973b843b852b663b498b365b391b361b380b39683b083908363b143b180b150b1b031))).map Grid.toRows)
private def box27970_11_gram43_run0 : Option (Grid 12) := box27970_11_gram43_run0Rows.map Grid.ofRows
private theorem box27970_11_gram43_run0_eq : (box27970_11_gram42_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b365b38593918390835273a863a25360b250b196815341403194b0325063b973b843b852b663b498b365b391b361b380b39683b083908363b143b180b150b1b031)) = box27970_11_gram43_run0 := by decide +kernel

private def box27970_11_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram43_run0.bind (run row27970Orientation.signs 14 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b3))).map Grid.toRows)
private def box27970_11_gram43_run32 : Option (Grid 12) := box27970_11_gram43_run32Rows.map Grid.ofRows
private theorem box27970_11_gram43_run32_eq : (box27970_11_gram43_run0.bind (run row27970Orientation.signs 14 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b3)) = box27970_11_gram43_run32 := by decide +kernel

private theorem box27970_11_gram43_run : box27970_11_gram42_left.bind (run row27970Orientation.signs 46 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b365b38593918390835273a863a25360b250b196815341403194b0325063b973b843b852b663b498b365b391b361b380b39683b083908363b143b180b150b1b031) = box27970_11_gram43_run32 :=
  run_from_eq row27970Orientation.signs 32 14 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b365b38593918390835273a863a25360b250b196815341403194b0325063b973b843b852b663b498b365b391b361b380b39683b083908363b143b180b150b1b031 box27970_11_gram43_run0_eq (box27970_11_gram43_run32_eq)

def box27970_11_gram43 : Tree 12 := .close 46 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b365b38593918390835273a863a25360b250b196815341403194b0325063b973b843b852b663b498b365b391b361b380b39683b083908363b143b180b150b1b031
private theorem box27970_11_gram43_checked : box27970_11_gram43.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram43_run (by decide +kernel)

private def box27970_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram42_right.bind (run row27970Orientation.signs 6 0x52b665b363b98593968398b3))).map Grid.toRows)
private def box27970_11_gram44_run0 : Option (Grid 12) := box27970_11_gram44_run0Rows.map Grid.ofRows
private theorem box27970_11_gram44_run0_eq : (box27970_11_gram42_right.bind (run row27970Orientation.signs 6 0x52b665b363b98593968398b3)) = box27970_11_gram44_run0 := by decide +kernel

private theorem box27970_11_gram44_run : box27970_11_gram42_right.bind (run row27970Orientation.signs 6 0x52b665b363b98593968398b3) = box27970_11_gram44_run0 :=
  box27970_11_gram44_run0_eq

private def box27970_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram44_run0 0 0 1 11 (73996836799323) false).map Grid.toRows)
private def box27970_11_gram44_left : Option (Grid 12) := box27970_11_gram44_leftRows.map Grid.ofRows
private theorem box27970_11_gram44_left_eq : splitChild? row27970Orientation.signs box27970_11_gram44_run0 0 0 1 11 (73996836799323) false = box27970_11_gram44_left := by decide +kernel

private def box27970_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram44_run0 0 0 1 11 (73996836799323) true).map Grid.toRows)
private def box27970_11_gram44_right : Option (Grid 12) := box27970_11_gram44_rightRows.map Grid.ofRows
private theorem box27970_11_gram44_right_eq : splitChild? row27970Orientation.signs box27970_11_gram44_run0 0 0 1 11 (73996836799323) true = box27970_11_gram44_right := by decide +kernel

private def box27970_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram44_left.bind (run row27970Orientation.signs 3 0x63b443b1b451))).map Grid.toRows)
private def box27970_11_gram45_run0 : Option (Grid 12) := box27970_11_gram45_run0Rows.map Grid.ofRows
private theorem box27970_11_gram45_run0_eq : (box27970_11_gram44_left.bind (run row27970Orientation.signs 3 0x63b443b1b451)) = box27970_11_gram45_run0 := by decide +kernel

private theorem box27970_11_gram45_run : box27970_11_gram44_left.bind (run row27970Orientation.signs 3 0x63b443b1b451) = box27970_11_gram45_run0 :=
  box27970_11_gram45_run0_eq

private def box27970_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram45_run0 0 0 3 11 (-122568702951422) false).map Grid.toRows)
private def box27970_11_gram45_left : Option (Grid 12) := box27970_11_gram45_leftRows.map Grid.ofRows
private theorem box27970_11_gram45_left_eq : splitChild? row27970Orientation.signs box27970_11_gram45_run0 0 0 3 11 (-122568702951422) false = box27970_11_gram45_left := by decide +kernel

private def box27970_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27970Orientation.signs box27970_11_gram45_run0 0 0 3 11 (-122568702951422) true).map Grid.toRows)
private def box27970_11_gram45_right : Option (Grid 12) := box27970_11_gram45_rightRows.map Grid.ofRows
private theorem box27970_11_gram45_right_eq : splitChild? row27970Orientation.signs box27970_11_gram45_run0 0 0 3 11 (-122568702951422) true = box27970_11_gram45_right := by decide +kernel

private def box27970_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram45_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b395b365b38593819391839083a863a25360b2b2615341403194b0325043b852b663b498b365b391b361b380b3b08343b150b1b031))).map Grid.toRows)
private def box27970_11_gram46_run0 : Option (Grid 12) := box27970_11_gram46_run0Rows.map Grid.ofRows
private theorem box27970_11_gram46_run0_eq : (box27970_11_gram45_left.bind (run row27970Orientation.signs 32 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b395b365b38593819391839083a863a25360b2b2615341403194b0325043b852b663b498b365b391b361b380b3b08343b150b1b031)) = box27970_11_gram46_run0 := by decide +kernel

private def box27970_11_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram46_run0.bind (run row27970Orientation.signs 8 0x90a4a062a281827194b0219092509230))).map Grid.toRows)
private def box27970_11_gram46_run32 : Option (Grid 12) := box27970_11_gram46_run32Rows.map Grid.ofRows
private theorem box27970_11_gram46_run32_eq : (box27970_11_gram46_run0.bind (run row27970Orientation.signs 8 0x90a4a062a281827194b0219092509230)) = box27970_11_gram46_run32 := by decide +kernel

private theorem box27970_11_gram46_run : box27970_11_gram45_left.bind (run row27970Orientation.signs 40 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b395b365b38593819391839083a863a25360b2b2615341403194b0325043b852b663b498b365b391b361b380b3b08343b150b1b031) = box27970_11_gram46_run32 :=
  run_from_eq row27970Orientation.signs 32 8 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b395b365b38593819391839083a863a25360b2b2615341403194b0325043b852b663b498b365b391b361b380b3b08343b150b1b031 box27970_11_gram46_run0_eq (box27970_11_gram46_run32_eq)

def box27970_11_gram46 : Tree 12 := .close 40 0x90a4a062a281827194b021909250923060b952b692a6a895a19496b395b365b38593819391839083a863a25360b2b2615341403194b0325043b852b663b498b365b391b361b380b3b08343b150b1b031
private theorem box27970_11_gram46_checked : box27970_11_gram46.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram45_left = true :=
  Tree.checkToFrom_close_eq box27970_11_gram46_run (by decide +kernel)

private def box27970_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram45_right.bind (run row27970Orientation.signs 31 0x9781972092a670b497a496b391b381939083a2539253b78191b03250a740a395a09592b498b395b394b391b381b380b3527353b143b170b150b140b1b031))).map Grid.toRows)
private def box27970_11_gram47_run0 : Option (Grid 12) := box27970_11_gram47_run0Rows.map Grid.ofRows
private theorem box27970_11_gram47_run0_eq : (box27970_11_gram45_right.bind (run row27970Orientation.signs 31 0x9781972092a670b497a496b391b381939083a2539253b78191b03250a740a395a09592b498b395b394b391b381b380b3527353b143b170b150b140b1b031)) = box27970_11_gram47_run0 := by decide +kernel

private theorem box27970_11_gram47_run : box27970_11_gram45_right.bind (run row27970Orientation.signs 31 0x9781972092a670b497a496b391b381939083a2539253b78191b03250a740a395a09592b498b395b394b391b381b380b3527353b143b170b150b140b1b031) = box27970_11_gram47_run0 :=
  box27970_11_gram47_run0_eq

def box27970_11_gram47 : Tree 12 := .close 31 0x9781972092a670b497a496b391b381939083a2539253b78191b03250a740a395a09592b498b395b394b391b381b380b3527353b143b170b150b140b1b031
private theorem box27970_11_gram47_checked : box27970_11_gram47.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram47_run (by decide +kernel)

def box27970_11_gram45 : Tree 12 := .split 3 0x63b443b1b451 3 11 (-122568702951422) box27970_11_gram46 box27970_11_gram47
private theorem box27970_11_gram45_checked : box27970_11_gram45.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram44_left = true :=
  Tree.checkToFrom_split_eq box27970_11_gram45_run box27970_11_gram45_left_eq box27970_11_gram45_right_eq box27970_11_gram46_checked box27970_11_gram47_checked

private def box27970_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27970_11_gram44_right.bind (run row27970Orientation.signs 27 0x90a4a06294b060b996b3b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5461b380b343b150b1b781b451b031))).map Grid.toRows)
private def box27970_11_gram48_run0 : Option (Grid 12) := box27970_11_gram48_run0Rows.map Grid.ofRows
private theorem box27970_11_gram48_run0_eq : (box27970_11_gram44_right.bind (run row27970Orientation.signs 27 0x90a4a06294b060b996b3b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5461b380b343b150b1b781b451b031)) = box27970_11_gram48_run0 := by decide +kernel

private theorem box27970_11_gram48_run : box27970_11_gram44_right.bind (run row27970Orientation.signs 27 0x90a4a06294b060b996b3b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5461b380b343b150b1b781b451b031) = box27970_11_gram48_run0 :=
  box27970_11_gram48_run0_eq

def box27970_11_gram48 : Tree 12 := .close 27 0x90a4a06294b060b996b3b0839083a25360b2b261534140313250a3b943b8528775b463b461b4ba5461b380b343b150b1b781b451b031
private theorem box27970_11_gram48_checked : box27970_11_gram48.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box27970_11_gram48_run (by decide +kernel)

def box27970_11_gram44 : Tree 12 := .split 6 0x52b665b363b98593968398b3 1 11 (73996836799323) box27970_11_gram45 box27970_11_gram48
private theorem box27970_11_gram44_checked : box27970_11_gram44.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram44_run box27970_11_gram44_left_eq box27970_11_gram44_right_eq box27970_11_gram45_checked box27970_11_gram48_checked

def box27970_11_gram42 : Tree 12 := .split 25 0xb083527363b9a39575b461b480b49683b08364b1b78182715341403173b843b863b471b480b461b384b143b1b781b451b031 3 11 (-128278863689441) box27970_11_gram43 box27970_11_gram44
private theorem box27970_11_gram42_checked : box27970_11_gram42.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram42_run box27970_11_gram42_left_eq box27970_11_gram42_right_eq box27970_11_gram43_checked box27970_11_gram44_checked

def box27970_11_gram34 : Tree 12 := .split 3 0xa89363b998b3 1 11 (67068141600148) box27970_11_gram35 box27970_11_gram42
private theorem box27970_11_gram34_checked : box27970_11_gram34.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram30_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram34_run box27970_11_gram34_left_eq box27970_11_gram34_right_eq box27970_11_gram35_checked box27970_11_gram42_checked

def box27970_11_gram30 : Tree 12 := .split 2 0xb781b451 3 11 (-139699185165479) box27970_11_gram31 box27970_11_gram34
theorem box27970_11_gram30_checked : box27970_11_gram30.checkToFrom row27970Orientation.signs (fun _ => false) box27970_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27970_11_gram30_run box27970_11_gram30_left_eq box27970_11_gram30_right_eq box27970_11_gram31_checked box27970_11_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
