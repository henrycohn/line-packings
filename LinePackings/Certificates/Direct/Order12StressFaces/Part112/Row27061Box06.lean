module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27061Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27061 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27061_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27061Pattern row27061Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box27061_6_start : Option (Grid 12) := box27061_6_startRows.map Grid.ofRows
private theorem box27061_6_start_eq : (some (angleStart row27061Pattern row27061Cuts (206004498580110, 206373934487043))) = box27061_6_start := by decide +kernel

private def box27061_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_start.bind (run row27061Orientation.signs 17 0xa89797a82160b0616031924061a490a48694a96465a3a653a04390438491a0419041))).map Grid.toRows)
private def box27061_6_gram0_run0 : Option (Grid 12) := box27061_6_gram0_run0Rows.map Grid.ofRows
private theorem box27061_6_gram0_run0_eq : (box27061_6_start.bind (run row27061Orientation.signs 17 0xa89797a82160b0616031924061a490a48694a96465a3a653a04390438491a0419041)) = box27061_6_gram0_run0 := by decide +kernel

private theorem box27061_6_gram0_run : box27061_6_start.bind (run row27061Orientation.signs 17 0xa89797a82160b0616031924061a490a48694a96465a3a653a04390438491a0419041) = box27061_6_gram0_run0 :=
  box27061_6_gram0_run0_eq

private def box27061_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram0_run0 0 0 4 11 (-111526183925456) false).map Grid.toRows)
private def box27061_6_gram0_left : Option (Grid 12) := box27061_6_gram0_leftRows.map Grid.ofRows
private theorem box27061_6_gram0_left_eq : splitChild? row27061Orientation.signs box27061_6_gram0_run0 0 0 4 11 (-111526183925456) false = box27061_6_gram0_left := by decide +kernel

private def box27061_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram0_run0 0 0 4 11 (-111526183925456) true).map Grid.toRows)
private def box27061_6_gram0_right : Option (Grid 12) := box27061_6_gram0_rightRows.map Grid.ofRows
private theorem box27061_6_gram0_right_eq : splitChild? row27061Orientation.signs box27061_6_gram0_run0 0 0 4 11 (-111526183925456) true = box27061_6_gram0_right := by decide +kernel

private def box27061_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram0_left.bind (run row27061Orientation.signs 14 0xb4a0b49090baa0b4b094b4a3ba43904393bab3a9b3a4b0a4b394ba64))).map Grid.toRows)
private def box27061_6_gram1_run0 : Option (Grid 12) := box27061_6_gram1_run0Rows.map Grid.ofRows
private theorem box27061_6_gram1_run0_eq : (box27061_6_gram0_left.bind (run row27061Orientation.signs 14 0xb4a0b49090baa0b4b094b4a3ba43904393bab3a9b3a4b0a4b394ba64)) = box27061_6_gram1_run0 := by decide +kernel

private theorem box27061_6_gram1_run : box27061_6_gram0_left.bind (run row27061Orientation.signs 14 0xb4a0b49090baa0b4b094b4a3ba43904393bab3a9b3a4b0a4b394ba64) = box27061_6_gram1_run0 :=
  box27061_6_gram1_run0_eq

def box27061_6_gram1 : Tree 12 := .close 14 0xb4a0b49090baa0b4b094b4a3ba43904393bab3a9b3a4b0a4b394ba64
private theorem box27061_6_gram1_checked : box27061_6_gram1.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box27061_6_gram1_run (by decide +kernel)

private def box27061_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram0_right.bind (run row27061Orientation.signs 1 0xb364))).map Grid.toRows)
private def box27061_6_gram2_run0 : Option (Grid 12) := box27061_6_gram2_run0Rows.map Grid.ofRows
private theorem box27061_6_gram2_run0_eq : (box27061_6_gram0_right.bind (run row27061Orientation.signs 1 0xb364)) = box27061_6_gram2_run0 := by decide +kernel

private theorem box27061_6_gram2_run : box27061_6_gram0_right.bind (run row27061Orientation.signs 1 0xb364) = box27061_6_gram2_run0 :=
  box27061_6_gram2_run0_eq

private def box27061_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram2_run0 0 0 1 11 (76307226707966) false).map Grid.toRows)
private def box27061_6_gram2_left : Option (Grid 12) := box27061_6_gram2_leftRows.map Grid.ofRows
private theorem box27061_6_gram2_left_eq : splitChild? row27061Orientation.signs box27061_6_gram2_run0 0 0 1 11 (76307226707966) false = box27061_6_gram2_left := by decide +kernel

private def box27061_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram2_run0 0 0 1 11 (76307226707966) true).map Grid.toRows)
private def box27061_6_gram2_right : Option (Grid 12) := box27061_6_gram2_rightRows.map Grid.ofRows
private theorem box27061_6_gram2_right_eq : splitChild? row27061Orientation.signs box27061_6_gram2_run0 0 0 1 11 (76307226707966) true = box27061_6_gram2_right := by decide +kernel

private def box27061_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351))).map Grid.toRows)
private def box27061_6_gram3_run0 : Option (Grid 12) := box27061_6_gram3_run0Rows.map Grid.ofRows
private theorem box27061_6_gram3_run0_eq : (box27061_6_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351)) = box27061_6_gram3_run0 := by decide +kernel

private theorem box27061_6_gram3_run : box27061_6_gram2_left.bind (run row27061Orientation.signs 5 0xb84384b1b891b361b351) = box27061_6_gram3_run0 :=
  box27061_6_gram3_run0_eq

def box27061_6_gram3 : Tree 12 := .close 5 0xb84384b1b891b361b351
private theorem box27061_6_gram3_checked : box27061_6_gram3.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box27061_6_gram3_run (by decide +kernel)

private def box27061_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram2_right.bind (run row27061Orientation.signs 1 0xb261))).map Grid.toRows)
private def box27061_6_gram4_run0 : Option (Grid 12) := box27061_6_gram4_run0Rows.map Grid.ofRows
private theorem box27061_6_gram4_run0_eq : (box27061_6_gram2_right.bind (run row27061Orientation.signs 1 0xb261)) = box27061_6_gram4_run0 := by decide +kernel

private theorem box27061_6_gram4_run : box27061_6_gram2_right.bind (run row27061Orientation.signs 1 0xb261) = box27061_6_gram4_run0 :=
  box27061_6_gram4_run0_eq

private def box27061_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram4_run0 0 0 4 11 (-65795146005717) false).map Grid.toRows)
private def box27061_6_gram4_left : Option (Grid 12) := box27061_6_gram4_leftRows.map Grid.ofRows
private theorem box27061_6_gram4_left_eq : splitChild? row27061Orientation.signs box27061_6_gram4_run0 0 0 4 11 (-65795146005717) false = box27061_6_gram4_left := by decide +kernel

private def box27061_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram4_run0 0 0 4 11 (-65795146005717) true).map Grid.toRows)
private def box27061_6_gram4_right : Option (Grid 12) := box27061_6_gram4_rightRows.map Grid.ofRows
private theorem box27061_6_gram4_right_eq : splitChild? row27061Orientation.signs box27061_6_gram4_run0 0 0 4 11 (-65795146005717) true = box27061_6_gram4_right := by decide +kernel

private def box27061_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram4_left.bind (run row27061Orientation.signs 4 0xb16596b4b3a4b394))).map Grid.toRows)
private def box27061_6_gram5_run0 : Option (Grid 12) := box27061_6_gram5_run0Rows.map Grid.ofRows
private theorem box27061_6_gram5_run0_eq : (box27061_6_gram4_left.bind (run row27061Orientation.signs 4 0xb16596b4b3a4b394)) = box27061_6_gram5_run0 := by decide +kernel

private theorem box27061_6_gram5_run : box27061_6_gram4_left.bind (run row27061Orientation.signs 4 0xb16596b4b3a4b394) = box27061_6_gram5_run0 :=
  box27061_6_gram5_run0_eq

private def box27061_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram5_run0 0 0 1 11 (103930354326391) false).map Grid.toRows)
private def box27061_6_gram5_left : Option (Grid 12) := box27061_6_gram5_leftRows.map Grid.ofRows
private theorem box27061_6_gram5_left_eq : splitChild? row27061Orientation.signs box27061_6_gram5_run0 0 0 1 11 (103930354326391) false = box27061_6_gram5_left := by decide +kernel

private def box27061_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27061Orientation.signs box27061_6_gram5_run0 0 0 1 11 (103930354326391) true).map Grid.toRows)
private def box27061_6_gram5_right : Option (Grid 12) := box27061_6_gram5_rightRows.map Grid.ofRows
private theorem box27061_6_gram5_right_eq : splitChild? row27061Orientation.signs box27061_6_gram5_run0 0 0 1 11 (103930354326391) true = box27061_6_gram5_right := by decide +kernel

private def box27061_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram5_left.bind (run row27061Orientation.signs 32 0x21b8b2a8219882a7a897a287a8b3ba91b891b361b26192618261a2902160612091bab8a9b3a997a890a4a194a094a964ba53a653a89186918291b361a041603192b6639496b1))).map Grid.toRows)
private def box27061_6_gram6_run0 : Option (Grid 12) := box27061_6_gram6_run0Rows.map Grid.ofRows
private theorem box27061_6_gram6_run0_eq : (box27061_6_gram5_left.bind (run row27061Orientation.signs 32 0x21b8b2a8219882a7a897a287a8b3ba91b891b361b26192618261a2902160612091bab8a9b3a997a890a4a194a094a964ba53a653a89186918291b361a041603192b6639496b1)) = box27061_6_gram6_run0 := by decide +kernel

private def box27061_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram6_run0.bind (run row27061Orientation.signs 3 0x21b8b2a82198))).map Grid.toRows)
private def box27061_6_gram6_run32 : Option (Grid 12) := box27061_6_gram6_run32Rows.map Grid.ofRows
private theorem box27061_6_gram6_run32_eq : (box27061_6_gram6_run0.bind (run row27061Orientation.signs 3 0x21b8b2a82198)) = box27061_6_gram6_run32 := by decide +kernel

private theorem box27061_6_gram6_run : box27061_6_gram5_left.bind (run row27061Orientation.signs 35 0x21b8b2a8219882a7a897a287a8b3ba91b891b361b26192618261a2902160612091bab8a9b3a997a890a4a194a094a964ba53a653a89186918291b361a041603192b6639496b1) = box27061_6_gram6_run32 :=
  run_from_eq row27061Orientation.signs 32 3 0x21b8b2a8219882a7a897a287a8b3ba91b891b361b26192618261a2902160612091bab8a9b3a997a890a4a194a094a964ba53a653a89186918291b361a041603192b6639496b1 box27061_6_gram6_run0_eq (box27061_6_gram6_run32_eq)

def box27061_6_gram6 : Tree 12 := .close 35 0x21b8b2a8219882a7a897a287a8b3ba91b891b361b26192618261a2902160612091bab8a9b3a997a890a4a194a094a964ba53a653a89186918291b361a041603192b6639496b1
private theorem box27061_6_gram6_checked : box27061_6_gram6.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box27061_6_gram6_run (by decide +kernel)

private def box27061_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram5_right.bind (run row27061Orientation.signs 32 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b19281536192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261))).map Grid.toRows)
private def box27061_6_gram7_run0 : Option (Grid 12) := box27061_6_gram7_run0Rows.map Grid.ofRows
private theorem box27061_6_gram7_run0_eq : (box27061_6_gram5_right.bind (run row27061Orientation.signs 32 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b19281536192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261)) = box27061_6_gram7_run0 := by decide +kernel

private def box27061_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram7_run0.bind (run row27061Orientation.signs 32 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964))).map Grid.toRows)
private def box27061_6_gram7_run32 : Option (Grid 12) := box27061_6_gram7_run32Rows.map Grid.ofRows
private theorem box27061_6_gram7_run32_eq : (box27061_6_gram7_run0.bind (run row27061Orientation.signs 32 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964)) = box27061_6_gram7_run32 := by decide +kernel

private def box27061_6_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram7_run32.bind (run row27061Orientation.signs 13 0x219882a7a86381638691a29196819261826186212130321082a7))).map Grid.toRows)
private def box27061_6_gram7_run64 : Option (Grid 12) := box27061_6_gram7_run64Rows.map Grid.ofRows
private theorem box27061_6_gram7_run64_eq : (box27061_6_gram7_run32.bind (run row27061Orientation.signs 13 0x219882a7a86381638691a29196819261826186212130321082a7)) = box27061_6_gram7_run64 := by decide +kernel

private theorem box27061_6_gram7_run : box27061_6_gram5_right.bind (run row27061Orientation.signs 77 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b19281536192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261) = box27061_6_gram7_run64 :=
  run_from_eq row27061Orientation.signs 32 45 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b19281536192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261 box27061_6_gram7_run0_eq (run_from_eq row27061Orientation.signs 32 13 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964 box27061_6_gram7_run32_eq (box27061_6_gram7_run64_eq))

def box27061_6_gram7 : Tree 12 := .close 77 0x219882a7a86381638691a29196819261826186212130321082a7a2878163826132618621a290219092819261219082a7a8919281a29082a79281a29082a790a4a194a094a964a653a89192815361a29082a790a4a194a094a964a65365b1a89192815361a29082a7b16590a4a194a094a964a65365b19281536192618261a2902160b16590a465b1a89186918291a041603192b6a1b561b5b261
private theorem box27061_6_gram7_checked : box27061_6_gram7.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box27061_6_gram7_run (by decide +kernel)

def box27061_6_gram5 : Tree 12 := .split 4 0xb16596b4b3a4b394 1 11 (103930354326391) box27061_6_gram6 box27061_6_gram7
private theorem box27061_6_gram5_checked : box27061_6_gram5.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box27061_6_gram5_run box27061_6_gram5_left_eq box27061_6_gram5_right_eq box27061_6_gram6_checked box27061_6_gram7_checked

private def box27061_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27061_6_gram4_right.bind (run row27061Orientation.signs 25 0x86918621219082a792b696b490b461a4a863b0438691b261a29092b6b496b196a6b496b4b3a481638691b49696b4b364b064))).map Grid.toRows)
private def box27061_6_gram8_run0 : Option (Grid 12) := box27061_6_gram8_run0Rows.map Grid.ofRows
private theorem box27061_6_gram8_run0_eq : (box27061_6_gram4_right.bind (run row27061Orientation.signs 25 0x86918621219082a792b696b490b461a4a863b0438691b261a29092b6b496b196a6b496b4b3a481638691b49696b4b364b064)) = box27061_6_gram8_run0 := by decide +kernel

private theorem box27061_6_gram8_run : box27061_6_gram4_right.bind (run row27061Orientation.signs 25 0x86918621219082a792b696b490b461a4a863b0438691b261a29092b6b496b196a6b496b4b3a481638691b49696b4b364b064) = box27061_6_gram8_run0 :=
  box27061_6_gram8_run0_eq

def box27061_6_gram8 : Tree 12 := .close 25 0x86918621219082a792b696b490b461a4a863b0438691b261a29092b6b496b196a6b496b4b3a481638691b49696b4b364b064
private theorem box27061_6_gram8_checked : box27061_6_gram8.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box27061_6_gram8_run (by decide +kernel)

def box27061_6_gram4 : Tree 12 := .split 1 0xb261 4 11 (-65795146005717) box27061_6_gram5 box27061_6_gram8
private theorem box27061_6_gram4_checked : box27061_6_gram4.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box27061_6_gram4_run box27061_6_gram4_left_eq box27061_6_gram4_right_eq box27061_6_gram5_checked box27061_6_gram8_checked

def box27061_6_gram2 : Tree 12 := .split 1 0xb364 1 11 (76307226707966) box27061_6_gram3 box27061_6_gram4
private theorem box27061_6_gram2_checked : box27061_6_gram2.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box27061_6_gram2_run box27061_6_gram2_left_eq box27061_6_gram2_right_eq box27061_6_gram3_checked box27061_6_gram4_checked

def box27061_6_gram0 : Tree 12 := .split 17 0xa89797a82160b0616031924061a490a48694a96465a3a653a04390438491a0419041 4 11 (-111526183925456) box27061_6_gram1 box27061_6_gram2
private theorem box27061_6_gram0_checked : box27061_6_gram0.checkToFrom row27061Orientation.signs (fun _ => false) box27061_6_start = true :=
  Tree.checkToFrom_split_eq box27061_6_gram0_run box27061_6_gram0_left_eq box27061_6_gram0_right_eq box27061_6_gram1_checked box27061_6_gram2_checked

def box27061_6 : CoherenceTree 12 := .box box27061_6_gram0

theorem box27061_6_checked : box27061_6.withAngles row27061Pattern row27061Orientation.signs row27061Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27061Pattern) (s := row27061Orientation.signs) (cuts := row27061Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box27061_6_gram0)
    box27061_6_start_eq box27061_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
