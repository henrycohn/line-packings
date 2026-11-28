module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part139.Row30388Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30388 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30388_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30388Pattern row30388Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box30388_5_start : Option (Grid 12) := box30388_5_startRows.map Grid.ofRows
private theorem box30388_5_start_eq : (some (angleStart row30388Pattern row30388Cuts (208590549928640, 208959985835573))) = box30388_5_start := by decide +kernel

private def box30388_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_start.bind (run row30388Orientation.signs 32 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143a0438043408131a061a9b2769276b394a1949184318440a3a0938143a0439043804376b965b963a943a943a891a831a8b597b5967695b894a793a08392734081))).map Grid.toRows)
private def box30388_5_gram0_run0 : Option (Grid 12) := box30388_5_gram0_run0Rows.map Grid.ofRows
private theorem box30388_5_gram0_run0_eq : (box30388_5_start.bind (run row30388Orientation.signs 32 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143a0438043408131a061a9b2769276b394a1949184318440a3a0938143a0439043804376b965b963a943a943a891a831a8b597b5967695b894a793a08392734081)) = box30388_5_gram0_run0 := by decide +kernel

private def box30388_5_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram0_run0.bind (run row30388Orientation.signs 32 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143))).map Grid.toRows)
private def box30388_5_gram0_run32 : Option (Grid 12) := box30388_5_gram0_run32Rows.map Grid.ofRows
private theorem box30388_5_gram0_run32_eq : (box30388_5_gram0_run0.bind (run row30388Orientation.signs 32 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143)) = box30388_5_gram0_run32 := by decide +kernel

private def box30388_5_gram0_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram0_run32.bind (run row30388Orientation.signs 3 0xb29690a370a3))).map Grid.toRows)
private def box30388_5_gram0_run64 : Option (Grid 12) := box30388_5_gram0_run64Rows.map Grid.ofRows
private theorem box30388_5_gram0_run64_eq : (box30388_5_gram0_run32.bind (run row30388Orientation.signs 3 0xb29690a370a3)) = box30388_5_gram0_run64 := by decide +kernel

private theorem box30388_5_gram0_run : box30388_5_start.bind (run row30388Orientation.signs 67 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143a0438043408131a061a9b2769276b394a1949184318440a3a0938143a0439043804376b965b963a943a943a891a831a8b597b5967695b894a793a08392734081) = box30388_5_gram0_run64 :=
  run_from_eq row30388Orientation.signs 32 35 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143a0438043408131a061a9b2769276b394a1949184318440a3a0938143a0439043804376b965b963a943a943a891a831a8b597b5967695b894a793a08392734081 box30388_5_gram0_run0_eq (run_from_eq row30388Orientation.signs 32 3 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143 box30388_5_gram0_run32_eq (box30388_5_gram0_run64_eq))

private def box30388_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_5_gram0_run64 0 0 6 8 (-163534397535132) false).map Grid.toRows)
private def box30388_5_gram0_left : Option (Grid 12) := box30388_5_gram0_leftRows.map Grid.ofRows
private theorem box30388_5_gram0_left_eq : splitChild? row30388Orientation.signs box30388_5_gram0_run64 0 0 6 8 (-163534397535132) false = box30388_5_gram0_left := by decide +kernel

private def box30388_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_5_gram0_run64 0 0 6 8 (-163534397535132) true).map Grid.toRows)
private def box30388_5_gram0_right : Option (Grid 12) := box30388_5_gram0_rightRows.map Grid.ofRows
private theorem box30388_5_gram0_right_eq : splitChild? row30388Orientation.signs box30388_5_gram0_run64 0 0 6 8 (-163534397535132) true = box30388_5_gram0_right := by decide +kernel

private def box30388_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram0_left.bind (run row30388Orientation.signs 3 0x806386a163a1))).map Grid.toRows)
private def box30388_5_gram1_run0 : Option (Grid 12) := box30388_5_gram1_run0Rows.map Grid.ofRows
private theorem box30388_5_gram1_run0_eq : (box30388_5_gram0_left.bind (run row30388Orientation.signs 3 0x806386a163a1)) = box30388_5_gram1_run0 := by decide +kernel

private theorem box30388_5_gram1_run : box30388_5_gram0_left.bind (run row30388Orientation.signs 3 0x806386a163a1) = box30388_5_gram1_run0 :=
  box30388_5_gram1_run0_eq

def box30388_5_gram1 : Tree 12 := .close 3 0x806386a163a1
private theorem box30388_5_gram1_checked : box30388_5_gram1.checkToFrom row30388Orientation.signs (fun _ => false) box30388_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box30388_5_gram1_run (by decide +kernel)

private def box30388_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram0_right.bind (run row30388Orientation.signs 32 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796b29670a3748321436592a76286a142313270a2109210879670a32143615286a142b7b2966592a7626152a2109210214342b774838796659286a1423132709210))).map Grid.toRows)
private def box30388_5_gram2_run0 : Option (Grid 12) := box30388_5_gram2_run0Rows.map Grid.ofRows
private theorem box30388_5_gram2_run0_eq : (box30388_5_gram0_right.bind (run row30388Orientation.signs 32 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796b29670a3748321436592a76286a142313270a2109210879670a32143615286a142b7b2966592a7626152a2109210214342b774838796659286a1423132709210)) = box30388_5_gram2_run0 := by decide +kernel

private def box30388_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram2_run0.bind (run row30388Orientation.signs 32 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796))).map Grid.toRows)
private def box30388_5_gram2_run32 : Option (Grid 12) := box30388_5_gram2_run32Rows.map Grid.ofRows
private theorem box30388_5_gram2_run32_eq : (box30388_5_gram2_run0.bind (run row30388Orientation.signs 32 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796)) = box30388_5_gram2_run32 := by decide +kernel

private def box30388_5_gram2_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram2_run32.bind (run row30388Orientation.signs 32 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1))).map Grid.toRows)
private def box30388_5_gram2_run64 : Option (Grid 12) := box30388_5_gram2_run64Rows.map Grid.ofRows
private theorem box30388_5_gram2_run64_eq : (box30388_5_gram2_run32.bind (run row30388Orientation.signs 32 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1)) = box30388_5_gram2_run64 := by decide +kernel

private def box30388_5_gram2_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram2_run64.bind (run row30388Orientation.signs 10 0x76b965b953a8b5975397b896b3a487a371a39783))).map Grid.toRows)
private def box30388_5_gram2_run96 : Option (Grid 12) := box30388_5_gram2_run96Rows.map Grid.ofRows
private theorem box30388_5_gram2_run96_eq : (box30388_5_gram2_run64.bind (run row30388Orientation.signs 10 0x76b965b953a8b5975397b896b3a487a371a39783)) = box30388_5_gram2_run96 := by decide +kernel

private theorem box30388_5_gram2_run : box30388_5_gram0_right.bind (run row30388Orientation.signs 106 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796b29670a3748321436592a76286a142313270a2109210879670a32143615286a142b7b2966592a7626152a2109210214342b774838796659286a1423132709210) = box30388_5_gram2_run96 :=
  run_from_eq row30388Orientation.signs 32 74 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796b29670a3748321436592a76286a142313270a2109210879670a32143615286a142b7b2966592a7626152a2109210214342b774838796659286a1423132709210 box30388_5_gram2_run0_eq (run_from_eq row30388Orientation.signs 32 42 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796 box30388_5_gram2_run32_eq (run_from_eq row30388Orientation.signs 32 10 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1 box30388_5_gram2_run64_eq (box30388_5_gram2_run96_eq)))

private def box30388_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_5_gram2_run96 0 0 2 10 (-171632061526006) false).map Grid.toRows)
private def box30388_5_gram2_left : Option (Grid 12) := box30388_5_gram2_leftRows.map Grid.ofRows
private theorem box30388_5_gram2_left_eq : splitChild? row30388Orientation.signs box30388_5_gram2_run96 0 0 2 10 (-171632061526006) false = box30388_5_gram2_left := by decide +kernel

private def box30388_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30388Orientation.signs box30388_5_gram2_run96 0 0 2 10 (-171632061526006) true).map Grid.toRows)
private def box30388_5_gram2_right : Option (Grid 12) := box30388_5_gram2_rightRows.map Grid.ofRows
private theorem box30388_5_gram2_right_eq : splitChild? row30388Orientation.signs box30388_5_gram2_run96 0 0 2 10 (-171632061526006) true = box30388_5_gram2_right := by decide +kernel

private def box30388_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram2_left.bind (run row30388Orientation.signs 6 0x5384537474a354a3a762a562))).map Grid.toRows)
private def box30388_5_gram3_run0 : Option (Grid 12) := box30388_5_gram3_run0Rows.map Grid.ofRows
private theorem box30388_5_gram3_run0_eq : (box30388_5_gram2_left.bind (run row30388Orientation.signs 6 0x5384537474a354a3a762a562)) = box30388_5_gram3_run0 := by decide +kernel

private theorem box30388_5_gram3_run : box30388_5_gram2_left.bind (run row30388Orientation.signs 6 0x5384537474a354a3a762a562) = box30388_5_gram3_run0 :=
  box30388_5_gram3_run0_eq

def box30388_5_gram3 : Tree 12 := .close 6 0x5384537474a354a3a762a562
private theorem box30388_5_gram3_checked : box30388_5_gram3.checkToFrom row30388Orientation.signs (fun _ => false) box30388_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box30388_5_gram3_run (by decide +kernel)

private def box30388_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram2_right.bind (run row30388Orientation.signs 32 0x432042b732b7b2a67285b3a4ba84ba73a7438743a243824374b2b8424231324042b7b2a6ba84ba73b873a76176b9b89682b5b3a4ba8471a39783ba73b8738243615286a1a76176b965b9b597b896b3a487a371a39783ba73615286a1a76121a076b965b9b597a276b3a4ba8487a371a39783ba736152a761))).map Grid.toRows)
private def box30388_5_gram4_run0 : Option (Grid 12) := box30388_5_gram4_run0Rows.map Grid.ofRows
private theorem box30388_5_gram4_run0_eq : (box30388_5_gram2_right.bind (run row30388Orientation.signs 32 0x432042b732b7b2a67285b3a4ba84ba73a7438743a243824374b2b8424231324042b7b2a6ba84ba73b873a76176b9b89682b5b3a4ba8471a39783ba73b8738243615286a1a76176b965b9b597b896b3a487a371a39783ba73615286a1a76121a076b965b9b597a276b3a4ba8487a371a39783ba736152a761)) = box30388_5_gram4_run0 := by decide +kernel

private def box30388_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30388_5_gram4_run0.bind (run row30388Orientation.signs 28 0x432042b732b7b2a67285b3a4ba84ba73a7438743a243824374b2b8424231324042b7b2a6ba84ba73b873a76176b9b89682b5b3a4ba8471a3))).map Grid.toRows)
private def box30388_5_gram4_run32 : Option (Grid 12) := box30388_5_gram4_run32Rows.map Grid.ofRows
private theorem box30388_5_gram4_run32_eq : (box30388_5_gram4_run0.bind (run row30388Orientation.signs 28 0x432042b732b7b2a67285b3a4ba84ba73a7438743a243824374b2b8424231324042b7b2a6ba84ba73b873a76176b9b89682b5b3a4ba8471a3)) = box30388_5_gram4_run32 := by decide +kernel

private theorem box30388_5_gram4_run : box30388_5_gram2_right.bind (run row30388Orientation.signs 60 0x432042b732b7b2a67285b3a4ba84ba73a7438743a243824374b2b8424231324042b7b2a6ba84ba73b873a76176b9b89682b5b3a4ba8471a39783ba73b8738243615286a1a76176b965b9b597b896b3a487a371a39783ba73615286a1a76121a076b965b9b597a276b3a4ba8487a371a39783ba736152a761) = box30388_5_gram4_run32 :=
  run_from_eq row30388Orientation.signs 32 28 0x432042b732b7b2a67285b3a4ba84ba73a7438743a243824374b2b8424231324042b7b2a6ba84ba73b873a76176b9b89682b5b3a4ba8471a39783ba73b8738243615286a1a76176b965b9b597b896b3a487a371a39783ba73615286a1a76121a076b965b9b597a276b3a4ba8487a371a39783ba736152a761 box30388_5_gram4_run0_eq (box30388_5_gram4_run32_eq)

def box30388_5_gram4 : Tree 12 := .close 60 0x432042b732b7b2a67285b3a4ba84ba73a7438743a243824374b2b8424231324042b7b2a6ba84ba73b873a76176b9b89682b5b3a4ba8471a39783ba73b8738243615286a1a76176b965b9b597b896b3a487a371a39783ba73615286a1a76121a076b965b9b597a276b3a4ba8487a371a39783ba736152a761
private theorem box30388_5_gram4_checked : box30388_5_gram4.checkToFrom row30388Orientation.signs (fun _ => false) box30388_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box30388_5_gram4_run (by decide +kernel)

def box30388_5_gram2 : Tree 12 := .split 106 0x76b965b953a8b5975397b896b3a487a371a39783ba73a56286a1a761b3a4ba8487a371a3ba736152a76176b965b9b597b896b3a4ba8471a39783ba7386a1a761b896b3a4ba8487a371a3ba732143a762615286a1423176b965b961b9b597b896b3a4b184b17497837483ba73a24321436152b34286a142313240612042b760a787a371a3a7837483214361524231327042b78796b29670a3748321436592a76286a142313270a2109210879670a32143615286a142b7b2966592a7626152a2109210214342b774838796659286a1423132709210 2 10 (-171632061526006) box30388_5_gram3 box30388_5_gram4
private theorem box30388_5_gram2_checked : box30388_5_gram2.checkToFrom row30388Orientation.signs (fun _ => false) box30388_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box30388_5_gram2_run box30388_5_gram2_left_eq box30388_5_gram2_right_eq box30388_5_gram3_checked box30388_5_gram4_checked

def box30388_5_gram0 : Tree 12 := .split 67 0xb29690a370a3a043a76261524081a210921090a3a0438043659240819210a194918490a38143a04380434081534131a02195a19491848143a0438043408131a0421021538143a0438043408131a061a9b2769276b394a1949184318440a3a0938143a0439043804376b965b963a943a943a891a831a8b597b5967695b894a793a08392734081 6 8 (-163534397535132) box30388_5_gram1 box30388_5_gram2
private theorem box30388_5_gram0_checked : box30388_5_gram0.checkToFrom row30388Orientation.signs (fun _ => false) box30388_5_start = true :=
  Tree.checkToFrom_split_eq box30388_5_gram0_run box30388_5_gram0_left_eq box30388_5_gram0_right_eq box30388_5_gram1_checked box30388_5_gram2_checked

def box30388_5 : CoherenceTree 12 := .box box30388_5_gram0

theorem box30388_5_checked : box30388_5.withAngles row30388Pattern row30388Orientation.signs row30388Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30388Pattern) (s := row30388Orientation.signs) (cuts := row30388Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box30388_5_gram0)
    box30388_5_start_eq box30388_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
