module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27084Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27084 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27084_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27084Pattern row27084Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27084_0_start : Option (Grid 12) := box27084_0_startRows.map Grid.ofRows
private theorem box27084_0_start_eq : (some (angleStart row27084Pattern row27084Cuts (203787883138514, 204157319045446))) = box27084_0_start := by decide +kernel

private def box27084_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_start.bind (run row27084Orientation.signs 16 0xa253904393529581321095b885a3b982829121504297a5b3a043904150212150))).map Grid.toRows)
private def box27084_0_gram0_run0 : Option (Grid 12) := box27084_0_gram0_run0Rows.map Grid.ofRows
private theorem box27084_0_gram0_run0_eq : (box27084_0_start.bind (run row27084Orientation.signs 16 0xa253904393529581321095b885a3b982829121504297a5b3a043904150212150)) = box27084_0_gram0_run0 := by decide +kernel

private theorem box27084_0_gram0_run : box27084_0_start.bind (run row27084Orientation.signs 16 0xa253904393529581321095b885a3b982829121504297a5b3a043904150212150) = box27084_0_gram0_run0 :=
  box27084_0_gram0_run0_eq

private def box27084_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_0_gram0_run0 0 0 0 6 (111307121307477) false).map Grid.toRows)
private def box27084_0_gram0_left : Option (Grid 12) := box27084_0_gram0_leftRows.map Grid.ofRows
private theorem box27084_0_gram0_left_eq : splitChild? row27084Orientation.signs box27084_0_gram0_run0 0 0 0 6 (111307121307477) false = box27084_0_gram0_left := by decide +kernel

private def box27084_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_0_gram0_run0 0 0 0 6 (111307121307477) true).map Grid.toRows)
private def box27084_0_gram0_right : Option (Grid 12) := box27084_0_gram0_rightRows.map Grid.ofRows
private theorem box27084_0_gram0_right_eq : splitChild? row27084Orientation.signs box27084_0_gram0_run0 0 0 0 6 (111307121307477) true = box27084_0_gram0_right := by decide +kernel

private def box27084_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram0_left.bind (run row27084Orientation.signs 22 0x21b9b175b2a3b28371928291b7812130321032bab283719282912130321032bab198b283b982829121909062))).map Grid.toRows)
private def box27084_0_gram1_run0 : Option (Grid 12) := box27084_0_gram1_run0Rows.map Grid.ofRows
private theorem box27084_0_gram1_run0_eq : (box27084_0_gram0_left.bind (run row27084Orientation.signs 22 0x21b9b175b2a3b28371928291b7812130321032bab283719282912130321032bab198b283b982829121909062)) = box27084_0_gram1_run0 := by decide +kernel

private theorem box27084_0_gram1_run : box27084_0_gram0_left.bind (run row27084Orientation.signs 22 0x21b9b175b2a3b28371928291b7812130321032bab283719282912130321032bab198b283b982829121909062) = box27084_0_gram1_run0 :=
  box27084_0_gram1_run0_eq

def box27084_0_gram1 : Tree 12 := .close 22 0x21b9b175b2a3b28371928291b7812130321032bab283719282912130321032bab198b283b982829121909062
private theorem box27084_0_gram1_checked : box27084_0_gram1.checkToFrom row27084Orientation.signs (fun _ => false) box27084_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27084_0_gram1_run (by decide +kernel)

private def box27084_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram0_right.bind (run row27084Orientation.signs 5 0x64a884a080a3b062a062))).map Grid.toRows)
private def box27084_0_gram2_run0 : Option (Grid 12) := box27084_0_gram2_run0Rows.map Grid.ofRows
private theorem box27084_0_gram2_run0_eq : (box27084_0_gram0_right.bind (run row27084Orientation.signs 5 0x64a884a080a3b062a062)) = box27084_0_gram2_run0 := by decide +kernel

private theorem box27084_0_gram2_run : box27084_0_gram0_right.bind (run row27084Orientation.signs 5 0x64a884a080a3b062a062) = box27084_0_gram2_run0 :=
  box27084_0_gram2_run0_eq

private def box27084_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_0_gram2_run0 0 0 4 6 (-115480505042262) false).map Grid.toRows)
private def box27084_0_gram2_left : Option (Grid 12) := box27084_0_gram2_leftRows.map Grid.ofRows
private theorem box27084_0_gram2_left_eq : splitChild? row27084Orientation.signs box27084_0_gram2_run0 0 0 4 6 (-115480505042262) false = box27084_0_gram2_left := by decide +kernel

private def box27084_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_0_gram2_run0 0 0 4 6 (-115480505042262) true).map Grid.toRows)
private def box27084_0_gram2_right : Option (Grid 12) := box27084_0_gram2_rightRows.map Grid.ofRows
private theorem box27084_0_gram2_right_eq : splitChild? row27084Orientation.signs box27084_0_gram2_run0 0 0 4 6 (-115480505042262) true = box27084_0_gram2_right := by decide +kernel

private def box27084_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram2_left.bind (run row27084Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27084_0_gram3_run0 : Option (Grid 12) := box27084_0_gram3_run0Rows.map Grid.ofRows
private theorem box27084_0_gram3_run0_eq : (box27084_0_gram2_left.bind (run row27084Orientation.signs 1 0xb496)) = box27084_0_gram3_run0 := by decide +kernel

private theorem box27084_0_gram3_run : box27084_0_gram2_left.bind (run row27084Orientation.signs 1 0xb496) = box27084_0_gram3_run0 :=
  box27084_0_gram3_run0_eq

private def box27084_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_0_gram3_run0 0 0 0 6 (157732220176461) false).map Grid.toRows)
private def box27084_0_gram3_left : Option (Grid 12) := box27084_0_gram3_leftRows.map Grid.ofRows
private theorem box27084_0_gram3_left_eq : splitChild? row27084Orientation.signs box27084_0_gram3_run0 0 0 0 6 (157732220176461) false = box27084_0_gram3_left := by decide +kernel

private def box27084_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27084Orientation.signs box27084_0_gram3_run0 0 0 0 6 (157732220176461) true).map Grid.toRows)
private def box27084_0_gram3_right : Option (Grid 12) := box27084_0_gram3_rightRows.map Grid.ofRows
private theorem box27084_0_gram3_right_eq : splitChild? row27084Orientation.signs box27084_0_gram3_run0 0 0 0 6 (157732220176461) true = box27084_0_gram3_right := by decide +kernel

private def box27084_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram3_left.bind (run row27084Orientation.signs 9 0xb9a8b943b4a0a940b43090b660a4b0a3a062))).map Grid.toRows)
private def box27084_0_gram4_run0 : Option (Grid 12) := box27084_0_gram4_run0Rows.map Grid.ofRows
private theorem box27084_0_gram4_run0_eq : (box27084_0_gram3_left.bind (run row27084Orientation.signs 9 0xb9a8b943b4a0a940b43090b660a4b0a3a062)) = box27084_0_gram4_run0 := by decide +kernel

private theorem box27084_0_gram4_run : box27084_0_gram3_left.bind (run row27084Orientation.signs 9 0xb9a8b943b4a0a940b43090b660a4b0a3a062) = box27084_0_gram4_run0 :=
  box27084_0_gram4_run0_eq

def box27084_0_gram4 : Tree 12 := .close 9 0xb9a8b943b4a0a940b43090b660a4b0a3a062
private theorem box27084_0_gram4_checked : box27084_0_gram4.checkToFrom row27084Orientation.signs (fun _ => false) box27084_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box27084_0_gram4_run (by decide +kernel)

private def box27084_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram3_right.bind (run row27084Orientation.signs 14 0x324042303210423121303294423142a6a25393523210216061406120))).map Grid.toRows)
private def box27084_0_gram5_run0 : Option (Grid 12) := box27084_0_gram5_run0Rows.map Grid.ofRows
private theorem box27084_0_gram5_run0_eq : (box27084_0_gram3_right.bind (run row27084Orientation.signs 14 0x324042303210423121303294423142a6a25393523210216061406120)) = box27084_0_gram5_run0 := by decide +kernel

private theorem box27084_0_gram5_run : box27084_0_gram3_right.bind (run row27084Orientation.signs 14 0x324042303210423121303294423142a6a25393523210216061406120) = box27084_0_gram5_run0 :=
  box27084_0_gram5_run0_eq

def box27084_0_gram5 : Tree 12 := .close 14 0x324042303210423121303294423142a6a25393523210216061406120
private theorem box27084_0_gram5_checked : box27084_0_gram5.checkToFrom row27084Orientation.signs (fun _ => false) box27084_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box27084_0_gram5_run (by decide +kernel)

def box27084_0_gram3 : Tree 12 := .split 1 0xb496 0 6 (157732220176461) box27084_0_gram4 box27084_0_gram5
private theorem box27084_0_gram3_checked : box27084_0_gram3.checkToFrom row27084Orientation.signs (fun _ => false) box27084_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box27084_0_gram3_run box27084_0_gram3_left_eq box27084_0_gram3_right_eq box27084_0_gram4_checked box27084_0_gram5_checked

private def box27084_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram2_right.bind (run row27084Orientation.signs 32 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410321095b850a790a4a394b9a385a3a253a04390437092a062935250219340213095b83295a39485a3a2539043935295b8a394b9a370919340b4a6429690a4a964))).map Grid.toRows)
private def box27084_0_gram6_run0 : Option (Grid 12) := box27084_0_gram6_run0Rows.map Grid.ofRows
private theorem box27084_0_gram6_run0_eq : (box27084_0_gram2_right.bind (run row27084Orientation.signs 32 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410321095b850a790a4a394b9a385a3a253a04390437092a062935250219340213095b83295a39485a3a2539043935295b8a394b9a370919340b4a6429690a4a964)) = box27084_0_gram6_run0 := by decide +kernel

private def box27084_0_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram6_run0.bind (run row27084Orientation.signs 32 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410))).map Grid.toRows)
private def box27084_0_gram6_run32 : Option (Grid 12) := box27084_0_gram6_run32Rows.map Grid.ofRows
private theorem box27084_0_gram6_run32_eq : (box27084_0_gram6_run0.bind (run row27084Orientation.signs 32 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410)) = box27084_0_gram6_run32 := by decide +kernel

private def box27084_0_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27084_0_gram6_run32.bind (run row27084Orientation.signs 8 0x407550b4507454b3b04374927092b462))).map Grid.toRows)
private def box27084_0_gram6_run64 : Option (Grid 12) := box27084_0_gram6_run64Rows.map Grid.ofRows
private theorem box27084_0_gram6_run64_eq : (box27084_0_gram6_run32.bind (run row27084Orientation.signs 8 0x407550b4507454b3b04374927092b462)) = box27084_0_gram6_run64 := by decide +kernel

private theorem box27084_0_gram6_run : box27084_0_gram2_right.bind (run row27084Orientation.signs 72 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410321095b850a790a4a394b9a385a3a253a04390437092a062935250219340213095b83295a39485a3a2539043935295b8a394b9a370919340b4a6429690a4a964) = box27084_0_gram6_run64 :=
  run_from_eq row27084Orientation.signs 32 40 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410321095b850a790a4a394b9a385a3a253a04390437092a062935250219340213095b83295a39485a3a2539043935295b8a394b9a370919340b4a6429690a4a964 box27084_0_gram6_run0_eq (run_from_eq row27084Orientation.signs 32 8 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410 box27084_0_gram6_run32_eq (box27084_0_gram6_run64_eq))

def box27084_0_gram6 : Tree 12 := .close 72 0x407550b4507454b3b04374927092b462b06290426042b281b451b251214042302130642054103210b1a8b19890a43294b9a342535092a0629352954282914231502174a03270215093407430a1305410321095b850a790a4a394b9a385a3a253a04390437092a062935250219340213095b83295a39485a3a2539043935295b8a394b9a370919340b4a6429690a4a964
private theorem box27084_0_gram6_checked : box27084_0_gram6.checkToFrom row27084Orientation.signs (fun _ => false) box27084_0_gram2_right = true :=
  Tree.checkToFrom_close_eq box27084_0_gram6_run (by decide +kernel)

def box27084_0_gram2 : Tree 12 := .split 5 0x64a884a080a3b062a062 4 6 (-115480505042262) box27084_0_gram3 box27084_0_gram6
private theorem box27084_0_gram2_checked : box27084_0_gram2.checkToFrom row27084Orientation.signs (fun _ => false) box27084_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27084_0_gram2_run box27084_0_gram2_left_eq box27084_0_gram2_right_eq box27084_0_gram3_checked box27084_0_gram6_checked

def box27084_0_gram0 : Tree 12 := .split 16 0xa253904393529581321095b885a3b982829121504297a5b3a043904150212150 0 6 (111307121307477) box27084_0_gram1 box27084_0_gram2
private theorem box27084_0_gram0_checked : box27084_0_gram0.checkToFrom row27084Orientation.signs (fun _ => false) box27084_0_start = true :=
  Tree.checkToFrom_split_eq box27084_0_gram0_run box27084_0_gram0_left_eq box27084_0_gram0_right_eq box27084_0_gram1_checked box27084_0_gram2_checked

def box27084_0 : CoherenceTree 12 := .box box27084_0_gram0

theorem box27084_0_checked : box27084_0.withAngles row27084Pattern row27084Orientation.signs row27084Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27084Pattern) (s := row27084Orientation.signs) (cuts := row27084Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27084_0_gram0)
    box27084_0_start_eq box27084_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
