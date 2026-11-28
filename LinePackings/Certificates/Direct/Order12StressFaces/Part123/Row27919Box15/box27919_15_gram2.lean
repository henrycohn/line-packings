module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box15.Bounds

/-! # Gram checks for row 27919 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram1_left.bind (run row27919Orientation.signs 32 0x61b5b47554b142b1b48132714251a54173b843b8528792b682b581b465b260b2b352b32196b7b2875287b47554b182b1b4815471b751b451b05185415021321097b871b521b5b175817576b25471b75171b5b175a174b283985385b2b352b78182713271))).map Grid.toRows)
private def box27919_15_gram2_run0 : Option (Grid 12) := box27919_15_gram2_run0Rows.map Grid.ofRows
private theorem box27919_15_gram2_run0_eq : (box27919_15_gram1_left.bind (run row27919Orientation.signs 32 0x61b5b47554b142b1b48132714251a54173b843b8528792b682b581b465b260b2b352b32196b7b2875287b47554b182b1b4815471b751b451b05185415021321097b871b521b5b175817576b25471b75171b5b175a174b283985385b2b352b78182713271)) = box27919_15_gram2_run0 := by decide +kernel

private def box27919_15_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram2_run0.bind (run row27919Orientation.signs 18 0x61b5b47554b142b1b48132714251a54173b843b8528792b682b581b465b260b2b352b321))).map Grid.toRows)
private def box27919_15_gram2_run32 : Option (Grid 12) := box27919_15_gram2_run32Rows.map Grid.ofRows
private theorem box27919_15_gram2_run32_eq : (box27919_15_gram2_run0.bind (run row27919Orientation.signs 18 0x61b5b47554b142b1b48132714251a54173b843b8528792b682b581b465b260b2b352b321)) = box27919_15_gram2_run32 := by decide +kernel

private theorem box27919_15_gram2_run : box27919_15_gram1_left.bind (run row27919Orientation.signs 50 0x61b5b47554b142b1b48132714251a54173b843b8528792b682b581b465b260b2b352b32196b7b2875287b47554b182b1b4815471b751b451b05185415021321097b871b521b5b175817576b25471b75171b5b175a174b283985385b2b352b78182713271) = box27919_15_gram2_run32 :=
  run_from_eq row27919Orientation.signs 32 18 0x61b5b47554b142b1b48132714251a54173b843b8528792b682b581b465b260b2b352b32196b7b2875287b47554b182b1b4815471b751b451b05185415021321097b871b521b5b175817576b25471b75171b5b175a174b283985385b2b352b78182713271 box27919_15_gram2_run0_eq (box27919_15_gram2_run32_eq)

private def box27919_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram2_run32 0 0 3 7 (58345504007255) false).map Grid.toRows)
private def box27919_15_gram2_left : Option (Grid 12) := box27919_15_gram2_leftRows.map Grid.ofRows
private theorem box27919_15_gram2_left_eq : splitChild? row27919Orientation.signs box27919_15_gram2_run32 0 0 3 7 (58345504007255) false = box27919_15_gram2_left := by decide +kernel

private def box27919_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram2_run32 0 0 3 7 (58345504007255) true).map Grid.toRows)
private def box27919_15_gram2_right : Option (Grid 12) := box27919_15_gram2_rightRows.map Grid.ofRows
private theorem box27919_15_gram2_right_eq : splitChild? row27919Orientation.signs box27919_15_gram2_run32 0 0 3 7 (58345504007255) true = box27919_15_gram2_right := by decide +kernel

private def box27919_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram2_left.bind (run row27919Orientation.signs 32 0xa3b9a253ba42a3b9a253ba42a3b9a253ba42a3b9a2539652ba42a3b9a253925395b2ba42a3b9a253925395b2ba42a3b9a253ba42534143505073a253925353414350a3b950735341403143505073ba427031))).map Grid.toRows)
private def box27919_15_gram3_run0 : Option (Grid 12) := box27919_15_gram3_run0Rows.map Grid.ofRows
private theorem box27919_15_gram3_run0_eq : (box27919_15_gram2_left.bind (run row27919Orientation.signs 32 0xa3b9a253ba42a3b9a253ba42a3b9a253ba42a3b9a2539652ba42a3b9a253925395b2ba42a3b9a253925395b2ba42a3b9a253ba42534143505073a253925353414350a3b950735341403143505073ba427031)) = box27919_15_gram3_run0 := by decide +kernel

private def box27919_15_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram3_run0.bind (run row27919Orientation.signs 9 0xa3b9a253ba42a3b9a253ba42a3b9a253ba42))).map Grid.toRows)
private def box27919_15_gram3_run32 : Option (Grid 12) := box27919_15_gram3_run32Rows.map Grid.ofRows
private theorem box27919_15_gram3_run32_eq : (box27919_15_gram3_run0.bind (run row27919Orientation.signs 9 0xa3b9a253ba42a3b9a253ba42a3b9a253ba42)) = box27919_15_gram3_run32 := by decide +kernel

private theorem box27919_15_gram3_run : box27919_15_gram2_left.bind (run row27919Orientation.signs 41 0xa3b9a253ba42a3b9a253ba42a3b9a253ba42a3b9a2539652ba42a3b9a253925395b2ba42a3b9a253925395b2ba42a3b9a253ba42534143505073a253925353414350a3b950735341403143505073ba427031) = box27919_15_gram3_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0xa3b9a253ba42a3b9a253ba42a3b9a253ba42a3b9a2539652ba42a3b9a253925395b2ba42a3b9a253925395b2ba42a3b9a253ba42534143505073a253925353414350a3b950735341403143505073ba427031 box27919_15_gram3_run0_eq (box27919_15_gram3_run32_eq)

private def box27919_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram3_run32 0 0 3 7 (45839981959939) false).map Grid.toRows)
private def box27919_15_gram3_left : Option (Grid 12) := box27919_15_gram3_leftRows.map Grid.ofRows
private theorem box27919_15_gram3_left_eq : splitChild? row27919Orientation.signs box27919_15_gram3_run32 0 0 3 7 (45839981959939) false = box27919_15_gram3_left := by decide +kernel

private def box27919_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_15_gram3_run32 0 0 3 7 (45839981959939) true).map Grid.toRows)
private def box27919_15_gram3_right : Option (Grid 12) := box27919_15_gram3_rightRows.map Grid.ofRows
private theorem box27919_15_gram3_right_eq : splitChild? row27919Orientation.signs box27919_15_gram3_run32 0 0 3 7 (45839981959939) true = box27919_15_gram3_right := by decide +kernel

private def box27919_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram3_left.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2a562b35263526152ba42327163b9a2b973b8328782b561b565b376838573a253925395b265b2b3526352ba4242515341a3b963b9b387528782b5857343717031))).map Grid.toRows)
private def box27919_15_gram4_run0 : Option (Grid 12) := box27919_15_gram4_run0Rows.map Grid.ofRows
private theorem box27919_15_gram4_run0_eq : (box27919_15_gram3_left.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2a562b35263526152ba42327163b9a2b973b8328782b561b565b376838573a253925395b265b2b3526352ba4242515341a3b963b9b387528782b5857343717031)) = box27919_15_gram4_run0 := by decide +kernel

private def box27919_15_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram4_run0.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2))).map Grid.toRows)
private def box27919_15_gram4_run32 : Option (Grid 12) := box27919_15_gram4_run32Rows.map Grid.ofRows
private theorem box27919_15_gram4_run32_eq : (box27919_15_gram4_run0.bind (run row27919Orientation.signs 32 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2)) = box27919_15_gram4_run32 := by decide +kernel

private def box27919_15_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram4_run32.bind (run row27919Orientation.signs 13 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a174))).map Grid.toRows)
private def box27919_15_gram4_run64 : Option (Grid 12) := box27919_15_gram4_run64Rows.map Grid.ofRows
private theorem box27919_15_gram4_run64_eq : (box27919_15_gram4_run32.bind (run row27919Orientation.signs 13 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a174)) = box27919_15_gram4_run64 := by decide +kernel

private theorem box27919_15_gram4_run : box27919_15_gram3_left.bind (run row27919Orientation.signs 77 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2a562b35263526152ba42327163b9a2b973b8328782b561b565b376838573a253925395b265b2b3526352ba4242515341a3b963b9b387528782b5857343717031) = box27919_15_gram4_run64 :=
  run_from_eq row27919Orientation.signs 32 45 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2a562b35263526152ba42327163b9a2b973b8328782b561b565b376838573a253925395b265b2b3526352ba4242515341a3b963b9b387528782b5857343717031 box27919_15_gram4_run0_eq (run_from_eq row27919Orientation.signs 32 13 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2 box27919_15_gram4_run32_eq (box27919_15_gram4_run64_eq))

def box27919_15_gram4 : Tree 12 := .close 77 0xb2a1ba61ba90213032b961a9b387328782b592a5a095a574a17496738573a763a563975395b291b2a562a162a062635291526132a3b963b973b8b387328792a682b5a295a574768396738573b07390736073a7639753925395b2a562b35263526152ba42327163b9a2b973b8328782b561b565b376838573a253925395b265b2b3526352ba4242515341a3b963b9b387528782b5857343717031
private theorem box27919_15_gram4_checked : box27919_15_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box27919_15_gram4_run (by decide +kernel)

private def box27919_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram3_right.bind (run row27919Orientation.signs 32 0xba61ba21ba90213061a9a295a095a574a17490735073a763a56397539253705391b2a562a0626352915276323210a3b963b9a2b960b2ba4242b14251b051b321532150212130a2b9b073a2539253b352ba4232717031))).map Grid.toRows)
private def box27919_15_gram5_run0 : Option (Grid 12) := box27919_15_gram5_run0Rows.map Grid.ofRows
private theorem box27919_15_gram5_run0_eq : (box27919_15_gram3_right.bind (run row27919Orientation.signs 32 0xba61ba21ba90213061a9a295a095a574a17490735073a763a56397539253705391b2a562a0626352915276323210a3b963b9a2b960b2ba4242b14251b051b321532150212130a2b9b073a2539253b352ba4232717031)) = box27919_15_gram5_run0 := by decide +kernel

private def box27919_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram5_run0.bind (run row27919Orientation.signs 11 0xba61ba21ba90213061a9a295a095a574a17490735073))).map Grid.toRows)
private def box27919_15_gram5_run32 : Option (Grid 12) := box27919_15_gram5_run32Rows.map Grid.ofRows
private theorem box27919_15_gram5_run32_eq : (box27919_15_gram5_run0.bind (run row27919Orientation.signs 11 0xba61ba21ba90213061a9a295a095a574a17490735073)) = box27919_15_gram5_run32 := by decide +kernel

private theorem box27919_15_gram5_run : box27919_15_gram3_right.bind (run row27919Orientation.signs 43 0xba61ba21ba90213061a9a295a095a574a17490735073a763a56397539253705391b2a562a0626352915276323210a3b963b9a2b960b2ba4242b14251b051b321532150212130a2b9b073a2539253b352ba4232717031) = box27919_15_gram5_run32 :=
  run_from_eq row27919Orientation.signs 32 11 0xba61ba21ba90213061a9a295a095a574a17490735073a763a56397539253705391b2a562a0626352915276323210a3b963b9a2b960b2ba4242b14251b051b321532150212130a2b9b073a2539253b352ba4232717031 box27919_15_gram5_run0_eq (box27919_15_gram5_run32_eq)

def box27919_15_gram5 : Tree 12 := .close 43 0xba61ba21ba90213061a9a295a095a574a17490735073a763a56397539253705391b2a562a0626352915276323210a3b963b9a2b960b2ba4242b14251b051b321532150212130a2b9b073a2539253b352ba4232717031
private theorem box27919_15_gram5_checked : box27919_15_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram5_run (by decide +kernel)

def box27919_15_gram3 : Tree 12 := .split 41 0xa3b9a253ba42a3b9a253ba42a3b9a253ba42a3b9a2539652ba42a3b9a253925395b2ba42a3b9a253925395b2ba42a3b9a253ba42534143505073a253925353414350a3b950735341403143505073ba427031 3 7 (45839981959939) box27919_15_gram4 box27919_15_gram5
private theorem box27919_15_gram3_checked : box27919_15_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram3_run box27919_15_gram3_left_eq box27919_15_gram3_right_eq box27919_15_gram4_checked box27919_15_gram5_checked

private def box27919_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_15_gram2_right.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_15_gram6_run0 : Option (Grid 12) := box27919_15_gram6_run0Rows.map Grid.ofRows
private theorem box27919_15_gram6_run0_eq : (box27919_15_gram2_right.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_15_gram6_run0 := by decide +kernel

private theorem box27919_15_gram6_run : box27919_15_gram2_right.bind (run row27919Orientation.signs 2 0x31203271) = box27919_15_gram6_run0 :=
  box27919_15_gram6_run0_eq

def box27919_15_gram6 : Tree 12 := .close 2 0x31203271
private theorem box27919_15_gram6_checked : box27919_15_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box27919_15_gram6_run (by decide +kernel)

def box27919_15_gram2 : Tree 12 := .split 50 0x61b5b47554b142b1b48132714251a54173b843b8528792b682b581b465b260b2b352b32196b7b2875287b47554b182b1b4815471b751b451b05185415021321097b871b521b5b175817576b25471b75171b5b175a174b283985385b2b352b78182713271 3 7 (58345504007255) box27919_15_gram3 box27919_15_gram6
theorem box27919_15_gram2_checked : box27919_15_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_15_gram2_run box27919_15_gram2_left_eq box27919_15_gram2_right_eq box27919_15_gram3_checked box27919_15_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
