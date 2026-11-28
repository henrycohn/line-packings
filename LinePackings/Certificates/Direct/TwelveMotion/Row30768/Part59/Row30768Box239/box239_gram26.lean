module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

public import LinePackings.Certificates.Direct.TwelveMotion.Row30768.Part59.Row30768Box239.Bounds

/-! # Motion replay on coherence interval 239
-/

@[expose] public section
namespace LinePackings.Certificates.Direct.TwelveMotion.Row30768
open Census Census.PackedDisk RankThreeGram

set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box239_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram22_right.bind (run (encodedSigns sides) 32 0xb79097404097b0a594857094a574b07490839743706250417631843180316031403197b0b5907590a73073104097b0a581958095948573946394a574849391839083985396439143714370626381b071b45143515341643180316031503197b0b5907590a7307310))).map Grid.toRows)
private def box239_gram26_run0 : Option (Grid 12) := box239_gram26_run0Rows.map Grid.ofRows
private theorem box239_gram26_run0_eq : (box239_gram22_right.bind (run (encodedSigns sides) 32 0xb79097404097b0a594857094a574b07490839743706250417631843180316031403197b0b5907590a73073104097b0a581958095948573946394a574849391839083985396439143714370626381b071b45143515341643180316031503197b0b5907590a7307310)) = box239_gram26_run0 := by decide +kernel

private def box239_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box239_gram26_run0.bind (run (encodedSigns sides) 20 0xb79097404097b0a594857094a574b07490839743706250417631843180316031403197b0b5907590))).map Grid.toRows)
private def box239_gram26_run32 : Option (Grid 12) := box239_gram26_run32Rows.map Grid.ofRows
private theorem box239_gram26_run32_eq : (box239_gram26_run0.bind (run (encodedSigns sides) 20 0xb79097404097b0a594857094a574b07490839743706250417631843180316031403197b0b5907590)) = box239_gram26_run32 := by decide +kernel

private theorem box239_gram26_run : box239_gram22_right.bind (run (encodedSigns sides) 52 0xb79097404097b0a594857094a574b07490839743706250417631843180316031403197b0b5907590a73073104097b0a581958095948573946394a574849391839083985396439143714370626381b071b45143515341643180316031503197b0b5907590a7307310) = box239_gram26_run32 :=
  run_from_eq (encodedSigns sides) 32 20 0xb79097404097b0a594857094a574b07490839743706250417631843180316031403197b0b5907590a73073104097b0a581958095948573946394a574849391839083985396439143714370626381b071b45143515341643180316031503197b0b5907590a7307310 box239_gram26_run0_eq (box239_gram26_run32_eq)

def box239_gram26 : Tree 12 := .close 52 0xb79097404097b0a594857094a574b07490839743706250417631843180316031403197b0b5907590a73073104097b0a581958095948573946394a574849391839083985396439143714370626381b071b45143515341643180316031503197b0b5907590a7307310
theorem box239_gram26_checked : box239_gram26.checkToFrom (encodedSigns sides) (finish box239Bounds) box239_gram22_right = true :=
  Tree.checkToFrom_close_eq box239_gram26_run (by decide +kernel)

end LinePackings.Certificates.Direct.TwelveMotion.Row30768
