module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part57.Row30768Box229.Bounds

/-! # Motion replay on coherence interval 229
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box229_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram21_right.bind (run (encodedSigns sides) 32 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071b45150417631843180316031403197b0b59075907540a73073104097b186b8a5b0a5948573946394a5748672706243517631843160315031403197b0a7307310))).map Grid.toRows)
private def box229_gram23_run0 : Option (Grid 12) := box229_gram23_run0Rows.map Grid.ofRows
private theorem box229_gram23_run0_eq : (box229_gram21_right.bind (run (encodedSigns sides) 32 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071b45150417631843180316031403197b0b59075907540a73073104097b186b8a5b0a5948573946394a5748672706243517631843160315031403197b0a7307310)) = box229_gram23_run0 := by decide +kernel

private def box229_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram23_run0.bind (run (encodedSigns sides) 32 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071))).map Grid.toRows)
private def box229_gram23_run32 : Option (Grid 12) := box229_gram23_run32Rows.map Grid.ofRows
private theorem box229_gram23_run32_eq : (box229_gram23_run0.bind (run (encodedSigns sides) 32 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071)) = box229_gram23_run32 := by decide +kernel

private def box229_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box229_gram23_run32.bind (run (encodedSigns sides) 2 0x431043ba))).map Grid.toRows)
private def box229_gram23_run64 : Option (Grid 12) := box229_gram23_run64Rows.map Grid.ofRows
private theorem box229_gram23_run64_eq : (box229_gram23_run32.bind (run (encodedSigns sides) 2 0x431043ba)) = box229_gram23_run64 := by decide +kernel

private theorem box229_gram23_run : box229_gram21_right.bind (run (encodedSigns sides) 66 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071b45150417631843180316031403197b0b59075907540a73073104097b186b8a5b0a5948573946394a5748672706243517631843160315031403197b0a7307310) = box229_gram23_run64 :=
  run_from_eq (encodedSigns sides) 32 34 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071b45150417631843180316031403197b0b59075907540a73073104097b186b8a5b0a5948573946394a5748672706243517631843160315031403197b0a7307310 box229_gram23_run0_eq (run_from_eq (encodedSigns sides) 32 2 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071 box229_gram23_run32_eq (box229_gram23_run64_eq))

def box229_gram23 : Tree 12 := .close 66 0x431043ba409794857062b371b45176318431603197b0b5909740731043ba63b94097b186b8a5b3a5b0a5819594857094a5747154a89391839083a95386727062b371b071b45150417631843180316031403197b0b59075907540a73073104097b186b8a5b0a5948573946394a5748672706243517631843160315031403197b0a7307310
theorem box229_gram23_checked : box229_gram23.checkToFrom (encodedSigns sides) (finish box229Bounds) box229_gram21_right = true :=
  Tree.checkToFrom_close_eq box229_gram23_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
