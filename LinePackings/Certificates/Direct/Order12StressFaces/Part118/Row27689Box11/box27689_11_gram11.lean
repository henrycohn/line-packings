module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27689Box11.Bounds

/-! # Gram checks for row 27689 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27689_11_gram11_run : box27689_11_gram5_right.bind (run row27689Orientation.signs 0 0x0) = box27689_11_gram5_right :=
  run_from_zero row27689Orientation.signs 0 box27689_11_gram5_right

private def box27689_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram5_right 0 0 3 7 (51948717060130) false).map Grid.toRows)
private def box27689_11_gram11_left : Option (Grid 12) := box27689_11_gram11_leftRows.map Grid.ofRows
private theorem box27689_11_gram11_left_eq : splitChild? row27689Orientation.signs box27689_11_gram5_right 0 0 3 7 (51948717060130) false = box27689_11_gram11_left := by decide +kernel

private def box27689_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram5_right 0 0 3 7 (51948717060130) true).map Grid.toRows)
private def box27689_11_gram11_right : Option (Grid 12) := box27689_11_gram11_rightRows.map Grid.ofRows
private theorem box27689_11_gram11_right_eq : splitChild? row27689Orientation.signs box27689_11_gram5_right 0 0 3 7 (51948717060130) true = box27689_11_gram11_right := by decide +kernel

private def box27689_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram11_left.bind (run row27689Orientation.signs 9 0x43b9b4904375b0835471b38775a380737031))).map Grid.toRows)
private def box27689_11_gram12_run0 : Option (Grid 12) := box27689_11_gram12_run0Rows.map Grid.ofRows
private theorem box27689_11_gram12_run0_eq : (box27689_11_gram11_left.bind (run row27689Orientation.signs 9 0x43b9b4904375b0835471b38775a380737031)) = box27689_11_gram12_run0 := by decide +kernel

private theorem box27689_11_gram12_run : box27689_11_gram11_left.bind (run row27689Orientation.signs 9 0x43b9b4904375b0835471b38775a380737031) = box27689_11_gram12_run0 :=
  box27689_11_gram12_run0_eq

private def box27689_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram12_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27689_11_gram12_left : Option (Grid 12) := box27689_11_gram12_leftRows.map Grid.ofRows
private theorem box27689_11_gram12_left_eq : splitChild? row27689Orientation.signs box27689_11_gram12_run0 0 0 1 7 (-81468816110441) false = box27689_11_gram12_left := by decide +kernel

private def box27689_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram12_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27689_11_gram12_right : Option (Grid 12) := box27689_11_gram12_rightRows.map Grid.ofRows
private theorem box27689_11_gram12_right_eq : splitChild? row27689Orientation.signs box27689_11_gram12_run0 0 0 1 7 (-81468816110441) true = box27689_11_gram12_right := by decide +kernel

private def box27689_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram12_left.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083b0739043a47153414031b49043b9a4b884a7b387a173b073b781a4b8a3b8b394b1745471b490ba739043a4714031b187a187b083a173b0738073867143717031))).map Grid.toRows)
private def box27689_11_gram13_run0 : Option (Grid 12) := box27689_11_gram13_run0Rows.map Grid.ofRows
private theorem box27689_11_gram13_run0_eq : (box27689_11_gram12_left.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083b0739043a47153414031b49043b9a4b884a7b387a173b073b781a4b8a3b8b394b1745471b490ba739043a4714031b187a187b083a173b0738073867143717031)) = box27689_11_gram13_run0 := by decide +kernel

private def box27689_11_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram13_run0.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083))).map Grid.toRows)
private def box27689_11_gram13_run32 : Option (Grid 12) := box27689_11_gram13_run32Rows.map Grid.ofRows
private theorem box27689_11_gram13_run32_eq : (box27689_11_gram13_run0.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083)) = box27689_11_gram13_run32 := by decide +kernel

private def box27689_11_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram13_run32.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3))).map Grid.toRows)
private def box27689_11_gram13_run64 : Option (Grid 12) := box27689_11_gram13_run64Rows.map Grid.ofRows
private theorem box27689_11_gram13_run64_eq : (box27689_11_gram13_run32.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3)) = box27689_11_gram13_run64 := by decide +kernel

private def box27689_11_gram13_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram13_run64.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b7))).map Grid.toRows)
private def box27689_11_gram13_run96 : Option (Grid 12) := box27689_11_gram13_run96Rows.map Grid.ofRows
private theorem box27689_11_gram13_run96_eq : (box27689_11_gram13_run64.bind (run row27689Orientation.signs 32 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b7)) = box27689_11_gram13_run96 := by decide +kernel

private def box27689_11_gram13_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram13_run96.bind (run row27689Orientation.signs 18 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b490))).map Grid.toRows)
private def box27689_11_gram13_run128 : Option (Grid 12) := box27689_11_gram13_run128Rows.map Grid.ofRows
private theorem box27689_11_gram13_run128_eq : (box27689_11_gram13_run96.bind (run row27689Orientation.signs 18 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b490)) = box27689_11_gram13_run128 := by decide +kernel

private theorem box27689_11_gram13_run : box27689_11_gram12_left.bind (run row27689Orientation.signs 146 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083b0739043a47153414031b49043b9a4b884a7b387a173b073b781a4b8a3b8b394b1745471b490ba739043a4714031b187a187b083a173b0738073867143717031) = box27689_11_gram13_run128 :=
  run_from_eq row27689Orientation.signs 32 114 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083b0739043a47153414031b49043b9a4b884a7b387a173b073b781a4b8a3b8b394b1745471b490ba739043a4714031b187a187b083a173b0738073867143717031 box27689_11_gram13_run0_eq (run_from_eq row27689Orientation.signs 32 82 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083 box27689_11_gram13_run32_eq (run_from_eq row27689Orientation.signs 32 50 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3 box27689_11_gram13_run64_eq (run_from_eq row27689Orientation.signs 32 18 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b7 box27689_11_gram13_run96_eq (box27689_11_gram13_run128_eq))))

private def box27689_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram13_run128 0 0 3 7 (40786402991446) false).map Grid.toRows)
private def box27689_11_gram13_left : Option (Grid 12) := box27689_11_gram13_leftRows.map Grid.ofRows
private theorem box27689_11_gram13_left_eq : splitChild? row27689Orientation.signs box27689_11_gram13_run128 0 0 3 7 (40786402991446) false = box27689_11_gram13_left := by decide +kernel

private def box27689_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram13_run128 0 0 3 7 (40786402991446) true).map Grid.toRows)
private def box27689_11_gram13_right : Option (Grid 12) := box27689_11_gram13_rightRows.map Grid.ofRows
private theorem box27689_11_gram13_right_eq : splitChild? row27689Orientation.signs box27689_11_gram13_run128 0 0 3 7 (40786402991446) true = box27689_11_gram13_right := by decide +kernel

private def box27689_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram13_left.bind (run row27689Orientation.signs 3 0x43b9b3874371))).map Grid.toRows)
private def box27689_11_gram14_run0 : Option (Grid 12) := box27689_11_gram14_run0Rows.map Grid.ofRows
private theorem box27689_11_gram14_run0_eq : (box27689_11_gram13_left.bind (run row27689Orientation.signs 3 0x43b9b3874371)) = box27689_11_gram14_run0 := by decide +kernel

private theorem box27689_11_gram14_run : box27689_11_gram13_left.bind (run row27689Orientation.signs 3 0x43b9b3874371) = box27689_11_gram14_run0 :=
  box27689_11_gram14_run0_eq

def box27689_11_gram14 : Tree 12 := .close 3 0x43b9b3874371
private theorem box27689_11_gram14_checked : box27689_11_gram14.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram14_run (by decide +kernel)

private def box27689_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram13_right.bind (run row27689Orientation.signs 32 0xb17661a5b17476a3b493a673a173a65363527632537163b943b9a3b8b397b38752b69685b26598b375a35273b781b571957185715371b34197b0b490327098409740914043b984a7b387a38795b652b6b265b17475a3b08352738173b073807391439043b781b571a4715371b34170314031b4903270))).map Grid.toRows)
private def box27689_11_gram15_run0 : Option (Grid 12) := box27689_11_gram15_run0Rows.map Grid.ofRows
private theorem box27689_11_gram15_run0_eq : (box27689_11_gram13_right.bind (run row27689Orientation.signs 32 0xb17661a5b17476a3b493a673a173a65363527632537163b943b9a3b8b397b38752b69685b26598b375a35273b781b571957185715371b34197b0b490327098409740914043b984a7b387a38795b652b6b265b17475a3b08352738173b073807391439043b781b571a4715371b34170314031b4903270)) = box27689_11_gram15_run0 := by decide +kernel

private def box27689_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram15_run0.bind (run row27689Orientation.signs 27 0xb17661a5b17476a3b493a673a173a65363527632537163b943b9a3b8b397b38752b69685b26598b375a35273b781b571957185715371))).map Grid.toRows)
private def box27689_11_gram15_run32 : Option (Grid 12) := box27689_11_gram15_run32Rows.map Grid.ofRows
private theorem box27689_11_gram15_run32_eq : (box27689_11_gram15_run0.bind (run row27689Orientation.signs 27 0xb17661a5b17476a3b493a673a173a65363527632537163b943b9a3b8b397b38752b69685b26598b375a35273b781b571957185715371)) = box27689_11_gram15_run32 := by decide +kernel

private theorem box27689_11_gram15_run : box27689_11_gram13_right.bind (run row27689Orientation.signs 59 0xb17661a5b17476a3b493a673a173a65363527632537163b943b9a3b8b397b38752b69685b26598b375a35273b781b571957185715371b34197b0b490327098409740914043b984a7b387a38795b652b6b265b17475a3b08352738173b073807391439043b781b571a4715371b34170314031b4903270) = box27689_11_gram15_run32 :=
  run_from_eq row27689Orientation.signs 32 27 0xb17661a5b17476a3b493a673a173a65363527632537163b943b9a3b8b397b38752b69685b26598b375a35273b781b571957185715371b34197b0b490327098409740914043b984a7b387a38795b652b6b265b17475a3b08352738173b073807391439043b781b571a4715371b34170314031b4903270 box27689_11_gram15_run0_eq (box27689_11_gram15_run32_eq)

def box27689_11_gram15 : Tree 12 := .close 59 0xb17661a5b17476a3b493a673a173a65363527632537163b943b9a3b8b397b38752b69685b26598b375a35273b781b571957185715371b34197b0b490327098409740914043b984a7b387a38795b652b6b265b17475a3b08352738173b073807391439043b781b571a4715371b34170314031b4903270
private theorem box27689_11_gram15_checked : box27689_11_gram15.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram15_run (by decide +kernel)

def box27689_11_gram13 : Tree 12 := .split 146 0x43b9a3b8a4b781b7ba87b3879043b781b341403143b981b7b387b17475a3b7815341b49086b4b174b083a173b073904364814031b49043b9a3b881b784a7b397b387648586b4b174b083b0739043b78164818571a471547154314031b490974043b981b784a7b397b387648586b4b17475a3b083a173b0739043b78164818571a4715471534154314031b490974043b9a3b896b781b784a7b397b38752b66485b17475a3b083a173b0739043b781b5718571a471547154314031b490974043b9a4b8a3b881b784a7b387b394b17475a3a173b073b781b490a4b8a3b884a7b394b174b083b0739043a47153414031b49043b9a4b884a7b387a173b073b781a4b8a3b8b394b1745471b490ba739043a4714031b187a187b083a173b0738073867143717031 3 7 (40786402991446) box27689_11_gram14 box27689_11_gram15
private theorem box27689_11_gram13_checked : box27689_11_gram13.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram13_run box27689_11_gram13_left_eq box27689_11_gram13_right_eq box27689_11_gram14_checked box27689_11_gram15_checked

private def box27689_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram12_right.bind (run row27689Orientation.signs 32 0x43b9a3b8b387b394b17475a3b083b0739043b7814031b49043b9a3b8b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0739043b7814031b394b174b083ba73b49043b9b387b073b781b394b174b49090434031b083b073807343717031))).map Grid.toRows)
private def box27689_11_gram16_run0 : Option (Grid 12) := box27689_11_gram16_run0Rows.map Grid.ofRows
private theorem box27689_11_gram16_run0_eq : (box27689_11_gram12_right.bind (run row27689Orientation.signs 32 0x43b9a3b8b387b394b17475a3b083b0739043b7814031b49043b9a3b8b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0739043b7814031b394b174b083ba73b49043b9b387b073b781b394b174b49090434031b083b073807343717031)) = box27689_11_gram16_run0 := by decide +kernel

private def box27689_11_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram16_run0.bind (run row27689Orientation.signs 19 0x43b9a3b8b387b394b17475a3b083b0739043b7814031b49043b9a3b8b387b394b174b073b781))).map Grid.toRows)
private def box27689_11_gram16_run32 : Option (Grid 12) := box27689_11_gram16_run32Rows.map Grid.ofRows
private theorem box27689_11_gram16_run32_eq : (box27689_11_gram16_run0.bind (run row27689Orientation.signs 19 0x43b9a3b8b387b394b17475a3b083b0739043b7814031b49043b9a3b8b387b394b174b073b781)) = box27689_11_gram16_run32 := by decide +kernel

private theorem box27689_11_gram16_run : box27689_11_gram12_right.bind (run row27689Orientation.signs 51 0x43b9a3b8b387b394b17475a3b083b0739043b7814031b49043b9a3b8b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0739043b7814031b394b174b083ba73b49043b9b387b073b781b394b174b49090434031b083b073807343717031) = box27689_11_gram16_run32 :=
  run_from_eq row27689Orientation.signs 32 19 0x43b9a3b8b387b394b17475a3b083b0739043b7814031b49043b9a3b8b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0739043b7814031b394b174b083ba73b49043b9b387b073b781b394b174b49090434031b083b073807343717031 box27689_11_gram16_run0_eq (box27689_11_gram16_run32_eq)

private def box27689_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram16_run32 0 0 3 7 (40786402991446) false).map Grid.toRows)
private def box27689_11_gram16_left : Option (Grid 12) := box27689_11_gram16_leftRows.map Grid.ofRows
private theorem box27689_11_gram16_left_eq : splitChild? row27689Orientation.signs box27689_11_gram16_run32 0 0 3 7 (40786402991446) false = box27689_11_gram16_left := by decide +kernel

private def box27689_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram16_run32 0 0 3 7 (40786402991446) true).map Grid.toRows)
private def box27689_11_gram16_right : Option (Grid 12) := box27689_11_gram16_rightRows.map Grid.ofRows
private theorem box27689_11_gram16_right_eq : splitChild? row27689Orientation.signs box27689_11_gram16_run32 0 0 3 7 (40786402991446) true = box27689_11_gram16_right := by decide +kernel

private def box27689_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram16_left.bind (run row27689Orientation.signs 3 0x43b9b3874371))).map Grid.toRows)
private def box27689_11_gram17_run0 : Option (Grid 12) := box27689_11_gram17_run0Rows.map Grid.ofRows
private theorem box27689_11_gram17_run0_eq : (box27689_11_gram16_left.bind (run row27689Orientation.signs 3 0x43b9b3874371)) = box27689_11_gram17_run0 := by decide +kernel

private theorem box27689_11_gram17_run : box27689_11_gram16_left.bind (run row27689Orientation.signs 3 0x43b9b3874371) = box27689_11_gram17_run0 :=
  box27689_11_gram17_run0_eq

def box27689_11_gram17 : Tree 12 := .close 3 0x43b9b3874371
private theorem box27689_11_gram17_checked : box27689_11_gram17.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram17_run (by decide +kernel)

private def box27689_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram16_right.bind (run row27689Orientation.signs 32 0x7532537132717521321021b752b621a5b175b265b17475a3b273527353a27532b781b571b490b38752b6b394b17475a3b083b273a2735273b173a1732173b0739043b781b57153714031b490327043b9b387a387b394b17475a3b083b1738173b07380739043b781537170314031b490))).map Grid.toRows)
private def box27689_11_gram18_run0 : Option (Grid 12) := box27689_11_gram18_run0Rows.map Grid.ofRows
private theorem box27689_11_gram18_run0_eq : (box27689_11_gram16_right.bind (run row27689Orientation.signs 32 0x7532537132717521321021b752b621a5b175b265b17475a3b273527353a27532b781b571b490b38752b6b394b17475a3b083b273a2735273b173a1732173b0739043b781b57153714031b490327043b9b387a387b394b17475a3b083b1738173b07380739043b781537170314031b490)) = box27689_11_gram18_run0 := by decide +kernel

private def box27689_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram18_run0.bind (run row27689Orientation.signs 24 0x7532537132717521321021b752b621a5b175b265b17475a3b273527353a27532b781b571b490b38752b6b394b17475a3))).map Grid.toRows)
private def box27689_11_gram18_run32 : Option (Grid 12) := box27689_11_gram18_run32Rows.map Grid.ofRows
private theorem box27689_11_gram18_run32_eq : (box27689_11_gram18_run0.bind (run row27689Orientation.signs 24 0x7532537132717521321021b752b621a5b175b265b17475a3b273527353a27532b781b571b490b38752b6b394b17475a3)) = box27689_11_gram18_run32 := by decide +kernel

private theorem box27689_11_gram18_run : box27689_11_gram16_right.bind (run row27689Orientation.signs 56 0x7532537132717521321021b752b621a5b175b265b17475a3b273527353a27532b781b571b490b38752b6b394b17475a3b083b273a2735273b173a1732173b0739043b781b57153714031b490327043b9b387a387b394b17475a3b083b1738173b07380739043b781537170314031b490) = box27689_11_gram18_run32 :=
  run_from_eq row27689Orientation.signs 32 24 0x7532537132717521321021b752b621a5b175b265b17475a3b273527353a27532b781b571b490b38752b6b394b17475a3b083b273a2735273b173a1732173b0739043b781b57153714031b490327043b9b387a387b394b17475a3b083b1738173b07380739043b781537170314031b490 box27689_11_gram18_run0_eq (box27689_11_gram18_run32_eq)

def box27689_11_gram18 : Tree 12 := .close 56 0x7532537132717521321021b752b621a5b175b265b17475a3b273527353a27532b781b571b490b38752b6b394b17475a3b083b273a2735273b173a1732173b0739043b781b57153714031b490327043b9b387a387b394b17475a3b083b1738173b07380739043b781537170314031b490
private theorem box27689_11_gram18_checked : box27689_11_gram18.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram18_run (by decide +kernel)

def box27689_11_gram16 : Tree 12 := .split 51 0x43b9a3b8b387b394b17475a3b083b0739043b7814031b49043b9a3b8b387b394b174b073b781b490b394b174b08390434031b49043b9b387b0739043b7814031b394b174b083ba73b49043b9b387b073b781b394b174b49090434031b083b073807343717031 3 7 (40786402991446) box27689_11_gram17 box27689_11_gram18
private theorem box27689_11_gram16_checked : box27689_11_gram16.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram16_run box27689_11_gram16_left_eq box27689_11_gram16_right_eq box27689_11_gram17_checked box27689_11_gram18_checked

def box27689_11_gram12 : Tree 12 := .split 9 0x43b9b4904375b0835471b38775a380737031 1 7 (-81468816110441) box27689_11_gram13 box27689_11_gram16
private theorem box27689_11_gram12_checked : box27689_11_gram12.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram11_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram12_run box27689_11_gram12_left_eq box27689_11_gram12_right_eq box27689_11_gram13_checked box27689_11_gram16_checked

private def box27689_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram11_right.bind (run row27689Orientation.signs 4 0x4375547175a3a387))).map Grid.toRows)
private def box27689_11_gram19_run0 : Option (Grid 12) := box27689_11_gram19_run0Rows.map Grid.ofRows
private theorem box27689_11_gram19_run0_eq : (box27689_11_gram11_right.bind (run row27689Orientation.signs 4 0x4375547175a3a387)) = box27689_11_gram19_run0 := by decide +kernel

private theorem box27689_11_gram19_run : box27689_11_gram11_right.bind (run row27689Orientation.signs 4 0x4375547175a3a387) = box27689_11_gram19_run0 :=
  box27689_11_gram19_run0_eq

private def box27689_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram19_run0 0 0 1 7 (-81468816110441) false).map Grid.toRows)
private def box27689_11_gram19_left : Option (Grid 12) := box27689_11_gram19_leftRows.map Grid.ofRows
private theorem box27689_11_gram19_left_eq : splitChild? row27689Orientation.signs box27689_11_gram19_run0 0 0 1 7 (-81468816110441) false = box27689_11_gram19_left := by decide +kernel

private def box27689_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram19_run0 0 0 1 7 (-81468816110441) true).map Grid.toRows)
private def box27689_11_gram19_right : Option (Grid 12) := box27689_11_gram19_rightRows.map Grid.ofRows
private theorem box27689_11_gram19_right_eq : splitChild? row27689Orientation.signs box27689_11_gram19_run0 0 0 1 7 (-81468816110441) true = box27689_11_gram19_right := by decide +kernel

private def box27689_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram19_left.bind (run row27689Orientation.signs 5 0xa471a187507386717051))).map Grid.toRows)
private def box27689_11_gram20_run0 : Option (Grid 12) := box27689_11_gram20_run0Rows.map Grid.ofRows
private theorem box27689_11_gram20_run0_eq : (box27689_11_gram19_left.bind (run row27689Orientation.signs 5 0xa471a187507386717051)) = box27689_11_gram20_run0 := by decide +kernel

private theorem box27689_11_gram20_run : box27689_11_gram19_left.bind (run row27689Orientation.signs 5 0xa471a187507386717051) = box27689_11_gram20_run0 :=
  box27689_11_gram20_run0_eq

private def box27689_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram20_run0 0 0 3 7 (63111031128814) false).map Grid.toRows)
private def box27689_11_gram20_left : Option (Grid 12) := box27689_11_gram20_leftRows.map Grid.ofRows
private theorem box27689_11_gram20_left_eq : splitChild? row27689Orientation.signs box27689_11_gram20_run0 0 0 3 7 (63111031128814) false = box27689_11_gram20_left := by decide +kernel

private def box27689_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram20_run0 0 0 3 7 (63111031128814) true).map Grid.toRows)
private def box27689_11_gram20_right : Option (Grid 12) := box27689_11_gram20_rightRows.map Grid.ofRows
private theorem box27689_11_gram20_right_eq : splitChild? row27689Orientation.signs box27689_11_gram20_run0 0 0 3 7 (63111031128814) true = box27689_11_gram20_right := by decide +kernel

private def box27689_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram20_left.bind (run row27689Orientation.signs 32 0x63b995b7b174b781b571b490b174b083b49097409540b0976175217380739043967170515031403176213270974043a76185618475a3b193b0838073a45391439043857154715371705154315031403143a7648575a385732173a4718471547153713270b387a387a18775a38173537143717031))).map Grid.toRows)
private def box27689_11_gram21_run0 : Option (Grid 12) := box27689_11_gram21_run0Rows.map Grid.ofRows
private theorem box27689_11_gram21_run0_eq : (box27689_11_gram20_left.bind (run row27689Orientation.signs 32 0x63b995b7b174b781b571b490b174b083b49097409540b0976175217380739043967170515031403176213270974043a76185618475a3b193b0838073a45391439043857154715371705154315031403143a7648575a385732173a4718471547153713270b387a387a18775a38173537143717031)) = box27689_11_gram21_run0 := by decide +kernel

private def box27689_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram21_run0.bind (run row27689Orientation.signs 26 0x63b995b7b174b781b571b490b174b083b49097409540b0976175217380739043967170515031403176213270974043a761856184))).map Grid.toRows)
private def box27689_11_gram21_run32 : Option (Grid 12) := box27689_11_gram21_run32Rows.map Grid.ofRows
private theorem box27689_11_gram21_run32_eq : (box27689_11_gram21_run0.bind (run row27689Orientation.signs 26 0x63b995b7b174b781b571b490b174b083b49097409540b0976175217380739043967170515031403176213270974043a761856184)) = box27689_11_gram21_run32 := by decide +kernel

private theorem box27689_11_gram21_run : box27689_11_gram20_left.bind (run row27689Orientation.signs 58 0x63b995b7b174b781b571b490b174b083b49097409540b0976175217380739043967170515031403176213270974043a76185618475a3b193b0838073a45391439043857154715371705154315031403143a7648575a385732173a4718471547153713270b387a387a18775a38173537143717031) = box27689_11_gram21_run32 :=
  run_from_eq row27689Orientation.signs 32 26 0x63b995b7b174b781b571b490b174b083b49097409540b0976175217380739043967170515031403176213270974043a76185618475a3b193b0838073a45391439043857154715371705154315031403143a7648575a385732173a4718471547153713270b387a387a18775a38173537143717031 box27689_11_gram21_run0_eq (box27689_11_gram21_run32_eq)

private def box27689_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram21_run32 0 0 1 7 (-87066100680975) false).map Grid.toRows)
private def box27689_11_gram21_left : Option (Grid 12) := box27689_11_gram21_leftRows.map Grid.ofRows
private theorem box27689_11_gram21_left_eq : splitChild? row27689Orientation.signs box27689_11_gram21_run32 0 0 1 7 (-87066100680975) false = box27689_11_gram21_left := by decide +kernel

private def box27689_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram21_run32 0 0 1 7 (-87066100680975) true).map Grid.toRows)
private def box27689_11_gram21_right : Option (Grid 12) := box27689_11_gram21_rightRows.map Grid.ofRows
private theorem box27689_11_gram21_right_eq : splitChild? row27689Orientation.signs box27689_11_gram21_run32 0 0 1 7 (-87066100680975) true = box27689_11_gram21_right := by decide +kernel

private def box27689_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram21_left.bind (run row27689Orientation.signs 13 0x52b6b573b27352733270b39775a3b78153713271705175317031))).map Grid.toRows)
private def box27689_11_gram22_run0 : Option (Grid 12) := box27689_11_gram22_run0Rows.map Grid.ofRows
private theorem box27689_11_gram22_run0_eq : (box27689_11_gram21_left.bind (run row27689Orientation.signs 13 0x52b6b573b27352733270b39775a3b78153713271705175317031)) = box27689_11_gram22_run0 := by decide +kernel

private theorem box27689_11_gram22_run : box27689_11_gram21_left.bind (run row27689Orientation.signs 13 0x52b6b573b27352733270b39775a3b78153713271705175317031) = box27689_11_gram22_run0 :=
  box27689_11_gram22_run0_eq

def box27689_11_gram22 : Tree 12 := .close 13 0x52b6b573b27352733270b39775a3b78153713271705175317031
private theorem box27689_11_gram22_checked : box27689_11_gram22.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram22_run (by decide +kernel)

private def box27689_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram21_right.bind (run row27689Orientation.signs 21 0x21b6b1766175b193b273765391437632327063b9b3979675637575a39543b78196715371437170317621))).map Grid.toRows)
private def box27689_11_gram23_run0 : Option (Grid 12) := box27689_11_gram23_run0Rows.map Grid.ofRows
private theorem box27689_11_gram23_run0_eq : (box27689_11_gram21_right.bind (run row27689Orientation.signs 21 0x21b6b1766175b193b273765391437632327063b9b3979675637575a39543b78196715371437170317621)) = box27689_11_gram23_run0 := by decide +kernel

private theorem box27689_11_gram23_run : box27689_11_gram21_right.bind (run row27689Orientation.signs 21 0x21b6b1766175b193b273765391437632327063b9b3979675637575a39543b78196715371437170317621) = box27689_11_gram23_run0 :=
  box27689_11_gram23_run0_eq

def box27689_11_gram23 : Tree 12 := .close 21 0x21b6b1766175b193b273765391437632327063b9b3979675637575a39543b78196715371437170317621
private theorem box27689_11_gram23_checked : box27689_11_gram23.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram23_run (by decide +kernel)

def box27689_11_gram21 : Tree 12 := .split 58 0x63b995b7b174b781b571b490b174b083b49097409540b0976175217380739043967170515031403176213270974043a76185618475a3b193b0838073a45391439043857154715371705154315031403143a7648575a385732173a4718471547153713270b387a387a18775a38173537143717031 1 7 (-87066100680975) box27689_11_gram22 box27689_11_gram23
private theorem box27689_11_gram21_checked : box27689_11_gram21.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram21_run box27689_11_gram21_left_eq box27689_11_gram21_right_eq box27689_11_gram22_checked box27689_11_gram23_checked

private def box27689_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram20_right.bind (run row27689Orientation.signs 32 0x52b6b5848573b27352735471537173515431b490327084a743a7b397b097a475b08475a3b08390839873a4538053547153717351705150319840974085a784a775a38073a4535371705154315031403143a7b387a38775a353714371327175317031))).map Grid.toRows)
private def box27689_11_gram24_run0 : Option (Grid 12) := box27689_11_gram24_run0Rows.map Grid.ofRows
private theorem box27689_11_gram24_run0_eq : (box27689_11_gram20_right.bind (run row27689Orientation.signs 32 0x52b6b5848573b27352735471537173515431b490327084a743a7b397b097a475b08475a3b08390839873a4538053547153717351705150319840974085a784a775a38073a4535371705154315031403143a7b387a38775a353714371327175317031)) = box27689_11_gram24_run0 := by decide +kernel

private def box27689_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram24_run0.bind (run row27689Orientation.signs 17 0x52b6b5848573b27352735471537173515431b490327084a743a7b397b097a475b084))).map Grid.toRows)
private def box27689_11_gram24_run32 : Option (Grid 12) := box27689_11_gram24_run32Rows.map Grid.ofRows
private theorem box27689_11_gram24_run32_eq : (box27689_11_gram24_run0.bind (run row27689Orientation.signs 17 0x52b6b5848573b27352735471537173515431b490327084a743a7b397b097a475b084)) = box27689_11_gram24_run32 := by decide +kernel

private theorem box27689_11_gram24_run : box27689_11_gram20_right.bind (run row27689Orientation.signs 49 0x52b6b5848573b27352735471537173515431b490327084a743a7b397b097a475b08475a3b08390839873a4538053547153717351705150319840974085a784a775a38073a4535371705154315031403143a7b387a38775a353714371327175317031) = box27689_11_gram24_run32 :=
  run_from_eq row27689Orientation.signs 32 17 0x52b6b5848573b27352735471537173515431b490327084a743a7b397b097a475b08475a3b08390839873a4538053547153717351705150319840974085a784a775a38073a4535371705154315031403143a7b387a38775a353714371327175317031 box27689_11_gram24_run0_eq (box27689_11_gram24_run32_eq)

def box27689_11_gram24 : Tree 12 := .close 49 0x52b6b5848573b27352735471537173515431b490327084a743a7b397b097a475b08475a3b08390839873a4538053547153717351705150319840974085a784a775a38073a4535371705154315031403143a7b387a38775a353714371327175317031
private theorem box27689_11_gram24_checked : box27689_11_gram24.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram20_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram24_run (by decide +kernel)

def box27689_11_gram20 : Tree 12 := .split 5 0xa471a187507386717051 3 7 (63111031128814) box27689_11_gram21 box27689_11_gram24
private theorem box27689_11_gram20_checked : box27689_11_gram20.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram19_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram20_run box27689_11_gram20_left_eq box27689_11_gram20_right_eq box27689_11_gram21_checked box27689_11_gram24_checked

private def box27689_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram19_right.bind (run row27689Orientation.signs 2 0xb1878671))).map Grid.toRows)
private def box27689_11_gram25_run0 : Option (Grid 12) := box27689_11_gram25_run0Rows.map Grid.ofRows
private theorem box27689_11_gram25_run0_eq : (box27689_11_gram19_right.bind (run row27689Orientation.signs 2 0xb1878671)) = box27689_11_gram25_run0 := by decide +kernel

private theorem box27689_11_gram25_run : box27689_11_gram19_right.bind (run row27689Orientation.signs 2 0xb1878671) = box27689_11_gram25_run0 :=
  box27689_11_gram25_run0_eq

private def box27689_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram25_run0 0 0 3 7 (63111031128814) false).map Grid.toRows)
private def box27689_11_gram25_left : Option (Grid 12) := box27689_11_gram25_leftRows.map Grid.ofRows
private theorem box27689_11_gram25_left_eq : splitChild? row27689Orientation.signs box27689_11_gram25_run0 0 0 3 7 (63111031128814) false = box27689_11_gram25_left := by decide +kernel

private def box27689_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram25_run0 0 0 3 7 (63111031128814) true).map Grid.toRows)
private def box27689_11_gram25_right : Option (Grid 12) := box27689_11_gram25_rightRows.map Grid.ofRows
private theorem box27689_11_gram25_right_eq : splitChild? row27689Orientation.signs box27689_11_gram25_run0 0 0 3 7 (63111031128814) true = box27689_11_gram25_right := by decide +kernel

private def box27689_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram25_left.bind (run row27689Orientation.signs 12 0x403143a775a36372a4713270b387a387a187817343717031))).map Grid.toRows)
private def box27689_11_gram26_run0 : Option (Grid 12) := box27689_11_gram26_run0Rows.map Grid.ofRows
private theorem box27689_11_gram26_run0_eq : (box27689_11_gram25_left.bind (run row27689Orientation.signs 12 0x403143a775a36372a4713270b387a387a187817343717031)) = box27689_11_gram26_run0 := by decide +kernel

private theorem box27689_11_gram26_run : box27689_11_gram25_left.bind (run row27689Orientation.signs 12 0x403143a775a36372a4713270b387a387a187817343717031) = box27689_11_gram26_run0 :=
  box27689_11_gram26_run0_eq

private def box27689_11_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram26_run0 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27689_11_gram26_left : Option (Grid 12) := box27689_11_gram26_leftRows.map Grid.ofRows
private theorem box27689_11_gram26_left_eq : splitChild? row27689Orientation.signs box27689_11_gram26_run0 0 0 1 7 (-75871531539907) false = box27689_11_gram26_left := by decide +kernel

private def box27689_11_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram26_run0 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27689_11_gram26_right : Option (Grid 12) := box27689_11_gram26_rightRows.map Grid.ofRows
private theorem box27689_11_gram26_right_eq : splitChild? row27689Orientation.signs box27689_11_gram26_run0 0 0 1 7 (-75871531539907) true = box27689_11_gram26_right := by decide +kernel

private def box27689_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram26_left.bind (run row27689Orientation.signs 32 0x106361536372607276b163b960b9b397b17696756175b394b174967195717621b4909740618586b4b08475a38573217390436481857153714031b490327084a761a5648575a3b083817380739143904386718571a471537143717031))).map Grid.toRows)
private def box27689_11_gram27_run0 : Option (Grid 12) := box27689_11_gram27_run0Rows.map Grid.ofRows
private theorem box27689_11_gram27_run0_eq : (box27689_11_gram26_left.bind (run row27689Orientation.signs 32 0x106361536372607276b163b960b9b397b17696756175b394b174967195717621b4909740618586b4b08475a38573217390436481857153714031b490327084a761a5648575a3b083817380739143904386718571a471537143717031)) = box27689_11_gram27_run0 := by decide +kernel

private def box27689_11_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram27_run0.bind (run row27689Orientation.signs 14 0x106361536372607276b163b960b9b397b17696756175b394b1749671))).map Grid.toRows)
private def box27689_11_gram27_run32 : Option (Grid 12) := box27689_11_gram27_run32Rows.map Grid.ofRows
private theorem box27689_11_gram27_run32_eq : (box27689_11_gram27_run0.bind (run row27689Orientation.signs 14 0x106361536372607276b163b960b9b397b17696756175b394b1749671)) = box27689_11_gram27_run32 := by decide +kernel

private theorem box27689_11_gram27_run : box27689_11_gram26_left.bind (run row27689Orientation.signs 46 0x106361536372607276b163b960b9b397b17696756175b394b174967195717621b4909740618586b4b08475a38573217390436481857153714031b490327084a761a5648575a3b083817380739143904386718571a471537143717031) = box27689_11_gram27_run32 :=
  run_from_eq row27689Orientation.signs 32 14 0x106361536372607276b163b960b9b397b17696756175b394b174967195717621b4909740618586b4b08475a38573217390436481857153714031b490327084a761a5648575a3b083817380739143904386718571a471537143717031 box27689_11_gram27_run0_eq (box27689_11_gram27_run32_eq)

def box27689_11_gram27 : Tree 12 := .close 46 0x106361536372607276b163b960b9b397b17696756175b394b174967195717621b4909740618586b4b08475a38573217390436481857153714031b490327084a761a5648575a3b083817380739143904386718571a471537143717031
private theorem box27689_11_gram27_checked : box27689_11_gram27.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram26_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram27_run (by decide +kernel)

private def box27689_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram26_right.bind (run row27689Orientation.signs 32 0x40b6648564936372607276b163b964b7b17696756175b394b084b17475a376326321b49063b984a79685618586b4b394b084987321739043648195718571a471537197414031b49032709840974096b784a761a5648575a3b083a173817380739143904386718571a47184715471537143717031))).map Grid.toRows)
private def box27689_11_gram28_run0 : Option (Grid 12) := box27689_11_gram28_run0Rows.map Grid.ofRows
private theorem box27689_11_gram28_run0_eq : (box27689_11_gram26_right.bind (run row27689Orientation.signs 32 0x40b6648564936372607276b163b964b7b17696756175b394b084b17475a376326321b49063b984a79685618586b4b394b084987321739043648195718571a471537197414031b49032709840974096b784a761a5648575a3b083a173817380739143904386718571a47184715471537143717031)) = box27689_11_gram28_run0 := by decide +kernel

private def box27689_11_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram28_run0.bind (run row27689Orientation.signs 26 0x40b6648564936372607276b163b964b7b17696756175b394b084b17475a376326321b49063b984a79685618586b4b394b0849873))).map Grid.toRows)
private def box27689_11_gram28_run32 : Option (Grid 12) := box27689_11_gram28_run32Rows.map Grid.ofRows
private theorem box27689_11_gram28_run32_eq : (box27689_11_gram28_run0.bind (run row27689Orientation.signs 26 0x40b6648564936372607276b163b964b7b17696756175b394b084b17475a376326321b49063b984a79685618586b4b394b0849873)) = box27689_11_gram28_run32 := by decide +kernel

private theorem box27689_11_gram28_run : box27689_11_gram26_right.bind (run row27689Orientation.signs 58 0x40b6648564936372607276b163b964b7b17696756175b394b084b17475a376326321b49063b984a79685618586b4b394b084987321739043648195718571a471537197414031b49032709840974096b784a761a5648575a3b083a173817380739143904386718571a47184715471537143717031) = box27689_11_gram28_run32 :=
  run_from_eq row27689Orientation.signs 32 26 0x40b6648564936372607276b163b964b7b17696756175b394b084b17475a376326321b49063b984a79685618586b4b394b084987321739043648195718571a471537197414031b49032709840974096b784a761a5648575a3b083a173817380739143904386718571a47184715471537143717031 box27689_11_gram28_run0_eq (box27689_11_gram28_run32_eq)

def box27689_11_gram28 : Tree 12 := .close 58 0x40b6648564936372607276b163b964b7b17696756175b394b084b17475a376326321b49063b984a79685618586b4b394b084987321739043648195718571a471537197414031b49032709840974096b784a761a5648575a3b083a173817380739143904386718571a47184715471537143717031
private theorem box27689_11_gram28_checked : box27689_11_gram28.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram26_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram28_run (by decide +kernel)

def box27689_11_gram26 : Tree 12 := .split 12 0x403143a775a36372a4713270b387a387a187817343717031 1 7 (-75871531539907) box27689_11_gram27 box27689_11_gram28
private theorem box27689_11_gram26_checked : box27689_11_gram26.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram25_left = true :=
  Tree.checkToFrom_split_eq box27689_11_gram26_run box27689_11_gram26_left_eq box27689_11_gram26_right_eq box27689_11_gram27_checked box27689_11_gram28_checked

private def box27689_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram25_right.bind (run row27689Orientation.signs 32 0x95b6b176617596717621617576216175217376213270617521737051503176213270974075a3618561846485b193b5738573914385715471537170515031403143a775a32173a47153713270b387a387a18775a381735073537143717031))).map Grid.toRows)
private def box27689_11_gram29_run0 : Option (Grid 12) := box27689_11_gram29_run0Rows.map Grid.ofRows
private theorem box27689_11_gram29_run0_eq : (box27689_11_gram25_right.bind (run row27689Orientation.signs 32 0x95b6b176617596717621617576216175217376213270617521737051503176213270974075a3618561846485b193b5738573914385715471537170515031403143a775a32173a47153713270b387a387a18775a381735073537143717031)) = box27689_11_gram29_run0 := by decide +kernel

private def box27689_11_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram29_run0.bind (run row27689Orientation.signs 15 0x95b6b1766175967176216175762161752173762132706175217370515031))).map Grid.toRows)
private def box27689_11_gram29_run32 : Option (Grid 12) := box27689_11_gram29_run32Rows.map Grid.ofRows
private theorem box27689_11_gram29_run32_eq : (box27689_11_gram29_run0.bind (run row27689Orientation.signs 15 0x95b6b1766175967176216175762161752173762132706175217370515031)) = box27689_11_gram29_run32 := by decide +kernel

private theorem box27689_11_gram29_run : box27689_11_gram25_right.bind (run row27689Orientation.signs 47 0x95b6b176617596717621617576216175217376213270617521737051503176213270974075a3618561846485b193b5738573914385715471537170515031403143a775a32173a47153713270b387a387a18775a381735073537143717031) = box27689_11_gram29_run32 :=
  run_from_eq row27689Orientation.signs 32 15 0x95b6b176617596717621617576216175217376213270617521737051503176213270974075a3618561846485b193b5738573914385715471537170515031403143a775a32173a47153713270b387a387a18775a381735073537143717031 box27689_11_gram29_run0_eq (box27689_11_gram29_run32_eq)

private def box27689_11_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram29_run32 0 0 1 7 (-75871531539907) false).map Grid.toRows)
private def box27689_11_gram29_left : Option (Grid 12) := box27689_11_gram29_leftRows.map Grid.ofRows
private theorem box27689_11_gram29_left_eq : splitChild? row27689Orientation.signs box27689_11_gram29_run32 0 0 1 7 (-75871531539907) false = box27689_11_gram29_left := by decide +kernel

private def box27689_11_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27689Orientation.signs box27689_11_gram29_run32 0 0 1 7 (-75871531539907) true).map Grid.toRows)
private def box27689_11_gram29_right : Option (Grid 12) := box27689_11_gram29_rightRows.map Grid.ofRows
private theorem box27689_11_gram29_right_eq : splitChild? row27689Orientation.signs box27689_11_gram29_run32 0 0 1 7 (-75871531539907) true = box27689_11_gram29_right := by decide +kernel

private def box27689_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram29_left.bind (run row27689Orientation.signs 32 0xb754b562b281b2618261b490b17661758273527321739043b07286b176b154715371b261705154315031403176213270b176617575a3b193b083817321738073914353714371327170517031))).map Grid.toRows)
private def box27689_11_gram30_run0 : Option (Grid 12) := box27689_11_gram30_run0Rows.map Grid.ofRows
private theorem box27689_11_gram30_run0_eq : (box27689_11_gram29_left.bind (run row27689Orientation.signs 32 0xb754b562b281b2618261b490b17661758273527321739043b07286b176b154715371b261705154315031403176213270b176617575a3b193b083817321738073914353714371327170517031)) = box27689_11_gram30_run0 := by decide +kernel

private def box27689_11_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram30_run0.bind (run row27689Orientation.signs 6 0xb754b562b281b2618261b490))).map Grid.toRows)
private def box27689_11_gram30_run32 : Option (Grid 12) := box27689_11_gram30_run32Rows.map Grid.ofRows
private theorem box27689_11_gram30_run32_eq : (box27689_11_gram30_run0.bind (run row27689Orientation.signs 6 0xb754b562b281b2618261b490)) = box27689_11_gram30_run32 := by decide +kernel

private theorem box27689_11_gram30_run : box27689_11_gram29_left.bind (run row27689Orientation.signs 38 0xb754b562b281b2618261b490b17661758273527321739043b07286b176b154715371b261705154315031403176213270b176617575a3b193b083817321738073914353714371327170517031) = box27689_11_gram30_run32 :=
  run_from_eq row27689Orientation.signs 32 6 0xb754b562b281b2618261b490b17661758273527321739043b07286b176b154715371b261705154315031403176213270b176617575a3b193b083817321738073914353714371327170517031 box27689_11_gram30_run0_eq (box27689_11_gram30_run32_eq)

def box27689_11_gram30 : Tree 12 := .close 38 0xb754b562b281b2618261b490b17661758273527321739043b07286b176b154715371b261705154315031403176213270b176617575a3b193b083817321738073914353714371327170517031
private theorem box27689_11_gram30_checked : box27689_11_gram30.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram29_left = true :=
  Tree.checkToFrom_close_eq box27689_11_gram30_run (by decide +kernel)

private def box27689_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram29_right.bind (run row27689Orientation.signs 32 0xb072b76276b1b281b261b16060b9b1766175b08475a3b1939683827321739043b3726372b072607286b176b184715371b26140317621b4903270984063b9b1769675617575a3b193b08381738073954391439043b072847153714371b26170317621))).map Grid.toRows)
private def box27689_11_gram31_run0 : Option (Grid 12) := box27689_11_gram31_run0Rows.map Grid.ofRows
private theorem box27689_11_gram31_run0_eq : (box27689_11_gram29_right.bind (run row27689Orientation.signs 32 0xb072b76276b1b281b261b16060b9b1766175b08475a3b1939683827321739043b3726372b072607286b176b184715371b26140317621b4903270984063b9b1769675617575a3b193b08381738073954391439043b072847153714371b26170317621)) = box27689_11_gram31_run0 := by decide +kernel

private def box27689_11_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27689_11_gram31_run0.bind (run row27689Orientation.signs 17 0xb072b76276b1b281b261b16060b9b1766175b08475a3b1939683827321739043b372))).map Grid.toRows)
private def box27689_11_gram31_run32 : Option (Grid 12) := box27689_11_gram31_run32Rows.map Grid.ofRows
private theorem box27689_11_gram31_run32_eq : (box27689_11_gram31_run0.bind (run row27689Orientation.signs 17 0xb072b76276b1b281b261b16060b9b1766175b08475a3b1939683827321739043b372)) = box27689_11_gram31_run32 := by decide +kernel

private theorem box27689_11_gram31_run : box27689_11_gram29_right.bind (run row27689Orientation.signs 49 0xb072b76276b1b281b261b16060b9b1766175b08475a3b1939683827321739043b3726372b072607286b176b184715371b26140317621b4903270984063b9b1769675617575a3b193b08381738073954391439043b072847153714371b26170317621) = box27689_11_gram31_run32 :=
  run_from_eq row27689Orientation.signs 32 17 0xb072b76276b1b281b261b16060b9b1766175b08475a3b1939683827321739043b3726372b072607286b176b184715371b26140317621b4903270984063b9b1769675617575a3b193b08381738073954391439043b072847153714371b26170317621 box27689_11_gram31_run0_eq (box27689_11_gram31_run32_eq)

def box27689_11_gram31 : Tree 12 := .close 49 0xb072b76276b1b281b261b16060b9b1766175b08475a3b1939683827321739043b3726372b072607286b176b184715371b26140317621b4903270984063b9b1769675617575a3b193b08381738073954391439043b072847153714371b26170317621
private theorem box27689_11_gram31_checked : box27689_11_gram31.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram29_right = true :=
  Tree.checkToFrom_close_eq box27689_11_gram31_run (by decide +kernel)

def box27689_11_gram29 : Tree 12 := .split 47 0x95b6b176617596717621617576216175217376213270617521737051503176213270974075a3618561846485b193b5738573914385715471537170515031403143a775a32173a47153713270b387a387a18775a381735073537143717031 1 7 (-75871531539907) box27689_11_gram30 box27689_11_gram31
private theorem box27689_11_gram29_checked : box27689_11_gram29.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram25_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram29_run box27689_11_gram29_left_eq box27689_11_gram29_right_eq box27689_11_gram30_checked box27689_11_gram31_checked

def box27689_11_gram25 : Tree 12 := .split 2 0xb1878671 3 7 (63111031128814) box27689_11_gram26 box27689_11_gram29
private theorem box27689_11_gram25_checked : box27689_11_gram25.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram19_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram25_run box27689_11_gram25_left_eq box27689_11_gram25_right_eq box27689_11_gram26_checked box27689_11_gram29_checked

def box27689_11_gram19 : Tree 12 := .split 4 0x4375547175a3a387 1 7 (-81468816110441) box27689_11_gram20 box27689_11_gram25
private theorem box27689_11_gram19_checked : box27689_11_gram19.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram19_run box27689_11_gram19_left_eq box27689_11_gram19_right_eq box27689_11_gram20_checked box27689_11_gram25_checked

def box27689_11_gram11 : Tree 12 := .split 0 0x0 3 7 (51948717060130) box27689_11_gram12 box27689_11_gram19
theorem box27689_11_gram11_checked : box27689_11_gram11.checkToFrom row27689Orientation.signs (fun _ => false) box27689_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box27689_11_gram11_run box27689_11_gram11_left_eq box27689_11_gram11_right_eq box27689_11_gram12_checked box27689_11_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
