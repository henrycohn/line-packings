module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box14.Bounds

/-! # Gram checks for row 27679 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27679_14_gram16_run : box27679_14_gram15_left.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram15_left :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram15_left

private def box27679_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram15_left 0 0 3 4 (97893382374046) false).map Grid.toRows)
private def box27679_14_gram16_left : Option (Grid 12) := box27679_14_gram16_leftRows.map Grid.ofRows
private theorem box27679_14_gram16_left_eq : splitChild? row27679Orientation.signs box27679_14_gram15_left 0 0 3 4 (97893382374046) false = box27679_14_gram16_left := by decide +kernel

private def box27679_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram15_left 0 0 3 4 (97893382374046) true).map Grid.toRows)
private def box27679_14_gram16_right : Option (Grid 12) := box27679_14_gram16_rightRows.map Grid.ofRows
private theorem box27679_14_gram16_right_eq : splitChild? row27679Orientation.signs box27679_14_gram15_left 0 0 3 4 (97893382374046) true = box27679_14_gram16_right := by decide +kernel

private def box27679_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram16_left.bind (run row27679Orientation.signs 2 0x10959143))).map Grid.toRows)
private def box27679_14_gram17_run0 : Option (Grid 12) := box27679_14_gram17_run0Rows.map Grid.ofRows
private theorem box27679_14_gram17_run0_eq : (box27679_14_gram16_left.bind (run row27679Orientation.signs 2 0x10959143)) = box27679_14_gram17_run0 := by decide +kernel

private theorem box27679_14_gram17_run : box27679_14_gram16_left.bind (run row27679Orientation.signs 2 0x10959143) = box27679_14_gram17_run0 :=
  box27679_14_gram17_run0_eq

def box27679_14_gram17 : Tree 12 := .close 2 0x10959143
private theorem box27679_14_gram17_checked : box27679_14_gram17.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram17_run (by decide +kernel)

private def box27679_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram16_right.bind (run row27679Orientation.signs 4 0xb083b36480434031))).map Grid.toRows)
private def box27679_14_gram18_run0 : Option (Grid 12) := box27679_14_gram18_run0Rows.map Grid.ofRows
private theorem box27679_14_gram18_run0_eq : (box27679_14_gram16_right.bind (run row27679Orientation.signs 4 0xb083b36480434031)) = box27679_14_gram18_run0 := by decide +kernel

private theorem box27679_14_gram18_run : box27679_14_gram16_right.bind (run row27679Orientation.signs 4 0xb083b36480434031) = box27679_14_gram18_run0 :=
  box27679_14_gram18_run0_eq

private def box27679_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram18_run0 0 0 1 7 (-79522313674161) false).map Grid.toRows)
private def box27679_14_gram18_left : Option (Grid 12) := box27679_14_gram18_leftRows.map Grid.ofRows
private theorem box27679_14_gram18_left_eq : splitChild? row27679Orientation.signs box27679_14_gram18_run0 0 0 1 7 (-79522313674161) false = box27679_14_gram18_left := by decide +kernel

private def box27679_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram18_run0 0 0 1 7 (-79522313674161) true).map Grid.toRows)
private def box27679_14_gram18_right : Option (Grid 12) := box27679_14_gram18_rightRows.map Grid.ofRows
private theorem box27679_14_gram18_right_eq : splitChild? row27679Orientation.signs box27679_14_gram18_run0 0 0 1 7 (-79522313674161) true = box27679_14_gram18_right := by decide +kernel

private def box27679_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram18_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_14_gram19_run0 : Option (Grid 12) := box27679_14_gram19_run0Rows.map Grid.ofRows
private theorem box27679_14_gram19_run0_eq : (box27679_14_gram18_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_14_gram19_run0 := by decide +kernel

private theorem box27679_14_gram19_run : box27679_14_gram18_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_14_gram19_run0 :=
  box27679_14_gram19_run0_eq

private def box27679_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram19_run0 0 0 3 4 (112240209801889) false).map Grid.toRows)
private def box27679_14_gram19_left : Option (Grid 12) := box27679_14_gram19_leftRows.map Grid.ofRows
private theorem box27679_14_gram19_left_eq : splitChild? row27679Orientation.signs box27679_14_gram19_run0 0 0 3 4 (112240209801889) false = box27679_14_gram19_left := by decide +kernel

private def box27679_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram19_run0 0 0 3 4 (112240209801889) true).map Grid.toRows)
private def box27679_14_gram19_right : Option (Grid 12) := box27679_14_gram19_rightRows.map Grid.ofRows
private theorem box27679_14_gram19_right_eq : splitChild? row27679Orientation.signs box27679_14_gram19_run0 0 0 3 4 (112240209801889) true = box27679_14_gram19_right := by decide +kernel

private def box27679_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram19_left.bind (run row27679Orientation.signs 32 0xa175a174758375a1a471a45175417341534185a7a18771a5a175549381939853758185a7a187a86581937563984386438543869184719541534186b985a7a897a6955493819375639843b643974195415341984085406493549361939143804375417341534154314031))).map Grid.toRows)
private def box27679_14_gram20_run0 : Option (Grid 12) := box27679_14_gram20_run0Rows.map Grid.ofRows
private theorem box27679_14_gram20_run0_eq : (box27679_14_gram19_left.bind (run row27679Orientation.signs 32 0xa175a174758375a1a471a45175417341534185a7a18771a5a175549381939853758185a7a187a86581937563984386438543869184719541534186b985a7a897a6955493819375639843b643974195415341984085406493549361939143804375417341534154314031)) = box27679_14_gram20_run0 := by decide +kernel

private def box27679_14_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram20_run0.bind (run row27679Orientation.signs 21 0xa175a174758375a1a471a45175417341534185a7a18771a5a175549381939853758185a7a187a8658193))).map Grid.toRows)
private def box27679_14_gram20_run32 : Option (Grid 12) := box27679_14_gram20_run32Rows.map Grid.ofRows
private theorem box27679_14_gram20_run32_eq : (box27679_14_gram20_run0.bind (run row27679Orientation.signs 21 0xa175a174758375a1a471a45175417341534185a7a18771a5a175549381939853758185a7a187a8658193)) = box27679_14_gram20_run32 := by decide +kernel

private theorem box27679_14_gram20_run : box27679_14_gram19_left.bind (run row27679Orientation.signs 53 0xa175a174758375a1a471a45175417341534185a7a18771a5a175549381939853758185a7a187a86581937563984386438543869184719541534186b985a7a897a6955493819375639843b643974195415341984085406493549361939143804375417341534154314031) = box27679_14_gram20_run32 :=
  run_from_eq row27679Orientation.signs 32 21 0xa175a174758375a1a471a45175417341534185a7a18771a5a175549381939853758185a7a187a86581937563984386438543869184719541534186b985a7a897a6955493819375639843b643974195415341984085406493549361939143804375417341534154314031 box27679_14_gram20_run0_eq (box27679_14_gram20_run32_eq)

def box27679_14_gram20 : Tree 12 := .close 53 0xa175a174758375a1a471a45175417341534185a7a18771a5a175549381939853758185a7a187a86581937563984386438543869184719541534186b985a7a897a6955493819375639843b643974195415341984085406493549361939143804375417341534154314031
private theorem box27679_14_gram20_checked : box27679_14_gram20.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram19_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram20_run (by decide +kernel)

private def box27679_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram19_right.bind (run row27679Orientation.signs 4 0x9843914390434031))).map Grid.toRows)
private def box27679_14_gram21_run0 : Option (Grid 12) := box27679_14_gram21_run0Rows.map Grid.ofRows
private theorem box27679_14_gram21_run0_eq : (box27679_14_gram19_right.bind (run row27679Orientation.signs 4 0x9843914390434031)) = box27679_14_gram21_run0 := by decide +kernel

private theorem box27679_14_gram21_run : box27679_14_gram19_right.bind (run row27679Orientation.signs 4 0x9843914390434031) = box27679_14_gram21_run0 :=
  box27679_14_gram21_run0_eq

private def box27679_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram21_run0 0 0 1 7 (-87979638910069) false).map Grid.toRows)
private def box27679_14_gram21_left : Option (Grid 12) := box27679_14_gram21_leftRows.map Grid.ofRows
private theorem box27679_14_gram21_left_eq : splitChild? row27679Orientation.signs box27679_14_gram21_run0 0 0 1 7 (-87979638910069) false = box27679_14_gram21_left := by decide +kernel

private def box27679_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram21_run0 0 0 1 7 (-87979638910069) true).map Grid.toRows)
private def box27679_14_gram21_right : Option (Grid 12) := box27679_14_gram21_rightRows.map Grid.ofRows
private theorem box27679_14_gram21_right_eq : splitChild? row27679Orientation.signs box27679_14_gram21_run0 0 0 1 7 (-87979638910069) true = box27679_14_gram21_right := by decide +kernel

private def box27679_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram21_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3a973a453957185715471854085a7a387a8b475a3a4535043a387a8b4a453547175a3a47375635341a387a89754719840a3978073756384719741754173417041))).map Grid.toRows)
private def box27679_14_gram22_run0 : Option (Grid 12) := box27679_14_gram22_run0Rows.map Grid.ofRows
private theorem box27679_14_gram22_run0_eq : (box27679_14_gram21_left.bind (run row27679Orientation.signs 32 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3a973a453957185715471854085a7a387a8b475a3a4535043a387a8b4a453547175a3a47375635341a387a89754719840a3978073756384719741754173417041)) = box27679_14_gram22_run0 := by decide +kernel

private def box27679_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram22_run0.bind (run row27679Orientation.signs 32 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3))).map Grid.toRows)
private def box27679_14_gram22_run32 : Option (Grid 12) := box27679_14_gram22_run32Rows.map Grid.ofRows
private theorem box27679_14_gram22_run32_eq : (box27679_14_gram22_run0.bind (run row27679Orientation.signs 32 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3)) = box27679_14_gram22_run32 := by decide +kernel

private def box27679_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram22_run32.bind (run row27679Orientation.signs 20 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471))).map Grid.toRows)
private def box27679_14_gram22_run64 : Option (Grid 12) := box27679_14_gram22_run64Rows.map Grid.ofRows
private theorem box27679_14_gram22_run64_eq : (box27679_14_gram22_run32.bind (run row27679Orientation.signs 20 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471)) = box27679_14_gram22_run64 := by decide +kernel

private theorem box27679_14_gram22_run : box27679_14_gram21_left.bind (run row27679Orientation.signs 84 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3a973a453957185715471854085a7a387a8b475a3a4535043a387a8b4a453547175a3a47375635341a387a89754719840a3978073756384719741754173417041) = box27679_14_gram22_run64 :=
  run_from_eq row27679Orientation.signs 32 52 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3a973a453957185715471854085a7a387a8b475a3a4535043a387a8b4a453547175a3a47375635341a387a89754719840a3978073756384719741754173417041 box27679_14_gram22_run0_eq (run_from_eq row27679Orientation.signs 32 20 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3 box27679_14_gram22_run32_eq (box27679_14_gram22_run64_eq))

def box27679_14_gram22 : Tree 12 := .close 84 0xa175a17475a3a453543153a7a38773a5a375a35475a3a4715341a840a387a175a35475a3a4715471a840a095a175a174a35475a3a973a4539571a47153415031a387a087a895a175a17475a3a973a453957185715471a0517051534185a7a387a895a175a17475a3a973a453957185715471854085a7a387a8b475a3a4535043a387a8b4a453547175a3a47375635341a387a89754719840a3978073756384719741754173417041
private theorem box27679_14_gram22_checked : box27679_14_gram22.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram22_run (by decide +kernel)

private def box27679_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram21_right.bind (run row27679Orientation.signs 7 0xa387a897a3975043987197417341))).map Grid.toRows)
private def box27679_14_gram23_run0 : Option (Grid 12) := box27679_14_gram23_run0Rows.map Grid.ofRows
private theorem box27679_14_gram23_run0_eq : (box27679_14_gram21_right.bind (run row27679Orientation.signs 7 0xa387a897a3975043987197417341)) = box27679_14_gram23_run0 := by decide +kernel

private theorem box27679_14_gram23_run : box27679_14_gram21_right.bind (run row27679Orientation.signs 7 0xa387a897a3975043987197417341) = box27679_14_gram23_run0 :=
  box27679_14_gram23_run0_eq

private def box27679_14_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram23_run0 0 0 3 4 (119413623515811) false).map Grid.toRows)
private def box27679_14_gram23_left : Option (Grid 12) := box27679_14_gram23_leftRows.map Grid.ofRows
private theorem box27679_14_gram23_left_eq : splitChild? row27679Orientation.signs box27679_14_gram23_run0 0 0 3 4 (119413623515811) false = box27679_14_gram23_left := by decide +kernel

private def box27679_14_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram23_run0 0 0 3 4 (119413623515811) true).map Grid.toRows)
private def box27679_14_gram23_right : Option (Grid 12) := box27679_14_gram23_rightRows.map Grid.ofRows
private theorem box27679_14_gram23_right_eq : splitChild? row27679Orientation.signs box27679_14_gram23_run0 0 0 3 4 (119413623515811) true = box27679_14_gram23_right := by decide +kernel

private def box27679_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram23_left.bind (run row27679Orientation.signs 31 0x71a5a17575a3a387a187a8958193a97398438543857184715471974195419840851085a7a387a8b4a4738173807375639143804375417341534170415431))).map Grid.toRows)
private def box27679_14_gram24_run0 : Option (Grid 12) := box27679_14_gram24_run0Rows.map Grid.ofRows
private theorem box27679_14_gram24_run0_eq : (box27679_14_gram23_left.bind (run row27679Orientation.signs 31 0x71a5a17575a3a387a187a8958193a97398438543857184715471974195419840851085a7a387a8b4a4738173807375639143804375417341534170415431)) = box27679_14_gram24_run0 := by decide +kernel

private theorem box27679_14_gram24_run : box27679_14_gram23_left.bind (run row27679Orientation.signs 31 0x71a5a17575a3a387a187a8958193a97398438543857184715471974195419840851085a7a387a8b4a4738173807375639143804375417341534170415431) = box27679_14_gram24_run0 :=
  box27679_14_gram24_run0_eq

def box27679_14_gram24 : Tree 12 := .close 31 0x71a5a17575a3a387a187a8958193a97398438543857184715471974195419840851085a7a387a8b4a4738173807375639143804375417341534170415431
private theorem box27679_14_gram24_checked : box27679_14_gram24.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram23_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram24_run (by decide +kernel)

private def box27679_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram23_right.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471547185a7a387a187a895a8b475a3b1938193a9739873a453984398719571857154719741851085a7a397a387a8b475a3a4738173807375639143804373417041))).map Grid.toRows)
private def box27679_14_gram25_run0 : Option (Grid 12) := box27679_14_gram25_run0Rows.map Grid.ofRows
private theorem box27679_14_gram25_run0_eq : (box27679_14_gram23_right.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471547185a7a387a187a895a8b475a3b1938193a9739873a453984398719571857154719741851085a7a397a387a8b475a3a4738173807375639143804373417041)) = box27679_14_gram25_run0 := by decide +kernel

private def box27679_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram25_run0.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471))).map Grid.toRows)
private def box27679_14_gram25_run32 : Option (Grid 12) := box27679_14_gram25_run32Rows.map Grid.ofRows
private theorem box27679_14_gram25_run32_eq : (box27679_14_gram25_run0.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471)) = box27679_14_gram25_run32 := by decide +kernel

private def box27679_14_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram25_run32.bind (run row27679Orientation.signs 25 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5))).map Grid.toRows)
private def box27679_14_gram25_run64 : Option (Grid 12) := box27679_14_gram25_run64Rows.map Grid.ofRows
private theorem box27679_14_gram25_run64_eq : (box27679_14_gram25_run32.bind (run row27679Orientation.signs 25 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5)) = box27679_14_gram25_run64 := by decide +kernel

private theorem box27679_14_gram25_run : box27679_14_gram23_right.bind (run row27679Orientation.signs 89 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471547185a7a387a187a895a8b475a3b1938193a9739873a453984398719571857154719741851085a7a397a387a8b475a3a4738173807375639143804373417041) = box27679_14_gram25_run64 :=
  run_from_eq row27679Orientation.signs 32 57 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471547185a7a387a187a895a8b475a3b1938193a9739873a453984398719571857154719741851085a7a397a387a8b475a3a4738173807375639143804373417041 box27679_14_gram25_run0_eq (run_from_eq row27679Orientation.signs 32 25 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471 box27679_14_gram25_run32_eq (box27679_14_gram25_run64_eq))

def box27679_14_gram25 : Tree 12 := .close 89 0x1063607276816081705186b963b9b398b385b584819375839853984385438043b68154815081534185ba86b984a7b1a561a5a871b571a4715471a451b5a9a187a17575a3b1938193a9539843b643b781957184715341a387a6958695a395b384b18475a381939843a971a871957185718471547185a7a387a187a895a8b475a3b1938193a9739873a453984398719571857154719741851085a7a397a387a8b475a3a4738173807375639143804373417041
private theorem box27679_14_gram25_checked : box27679_14_gram25.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram23_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram25_run (by decide +kernel)

def box27679_14_gram23 : Tree 12 := .split 7 0xa387a897a3975043987197417341 3 4 (119413623515811) box27679_14_gram24 box27679_14_gram25
private theorem box27679_14_gram23_checked : box27679_14_gram23.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram21_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram23_run box27679_14_gram23_left_eq box27679_14_gram23_right_eq box27679_14_gram24_checked box27679_14_gram25_checked

def box27679_14_gram21 : Tree 12 := .split 4 0x9843914390434031 1 7 (-87979638910069) box27679_14_gram22 box27679_14_gram23
private theorem box27679_14_gram21_checked : box27679_14_gram21.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram19_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram21_run box27679_14_gram21_left_eq box27679_14_gram21_right_eq box27679_14_gram22_checked box27679_14_gram23_checked

def box27679_14_gram19 : Tree 12 := .split 1 0x7541 3 4 (112240209801889) box27679_14_gram20 box27679_14_gram21
private theorem box27679_14_gram19_checked : box27679_14_gram19.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram18_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram19_run box27679_14_gram19_left_eq box27679_14_gram19_right_eq box27679_14_gram20_checked box27679_14_gram21_checked

private theorem box27679_14_gram26_run : box27679_14_gram18_right.bind (run row27679Orientation.signs 0 0x0) = box27679_14_gram18_right :=
  run_from_zero row27679Orientation.signs 0 box27679_14_gram18_right

private def box27679_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram18_right 0 0 3 4 (112240209801889) false).map Grid.toRows)
private def box27679_14_gram26_left : Option (Grid 12) := box27679_14_gram26_leftRows.map Grid.ofRows
private theorem box27679_14_gram26_left_eq : splitChild? row27679Orientation.signs box27679_14_gram18_right 0 0 3 4 (112240209801889) false = box27679_14_gram26_left := by decide +kernel

private def box27679_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram18_right 0 0 3 4 (112240209801889) true).map Grid.toRows)
private def box27679_14_gram26_right : Option (Grid 12) := box27679_14_gram26_rightRows.map Grid.ofRows
private theorem box27679_14_gram26_right_eq : splitChild? row27679Orientation.signs box27679_14_gram18_right 0 0 3 4 (112240209801889) true = box27679_14_gram26_right := by decide +kernel

private def box27679_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram26_left.bind (run row27679Orientation.signs 32 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064b593859381939843b643b04360435091b78195717561974153419840b740b19661946094b084b36464935493b1939143b0439043804353417041643154314031))).map Grid.toRows)
private def box27679_14_gram27_run0 : Option (Grid 12) := box27679_14_gram27_run0Rows.map Grid.ofRows
private theorem box27679_14_gram27_run0_eq : (box27679_14_gram26_left.bind (run row27679Orientation.signs 32 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064b593859381939843b643b04360435091b78195717561974153419840b740b19661946094b084b36464935493b1939143b0439043804353417041643154314031)) = box27679_14_gram27_run0 := by decide +kernel

private def box27679_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram27_run0.bind (run row27679Orientation.signs 32 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064))).map Grid.toRows)
private def box27679_14_gram27_run32 : Option (Grid 12) := box27679_14_gram27_run32Rows.map Grid.ofRows
private theorem box27679_14_gram27_run32_eq : (box27679_14_gram27_run0.bind (run row27679Orientation.signs 32 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064)) = box27679_14_gram27_run32 := by decide +kernel

private def box27679_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram27_run32.bind (run row27679Orientation.signs 13 0x7062768170816081805185ba86b9b598b596a895619581939853))).map Grid.toRows)
private def box27679_14_gram27_run64 : Option (Grid 12) := box27679_14_gram27_run64Rows.map Grid.ofRows
private theorem box27679_14_gram27_run64_eq : (box27679_14_gram27_run32.bind (run row27679Orientation.signs 13 0x7062768170816081805185ba86b9b598b596a895619581939853)) = box27679_14_gram27_run64 := by decide +kernel

private theorem box27679_14_gram27_run : box27679_14_gram26_left.bind (run row27679Orientation.signs 77 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064b593859381939843b643b04360435091b78195717561974153419840b740b19661946094b084b36464935493b1939143b0439043804353417041643154314031) = box27679_14_gram27_run64 :=
  run_from_eq row27679Orientation.signs 32 45 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064b593859381939843b643b04360435091b78195717561974153419840b740b19661946094b084b36464935493b1939143b0439043804353417041643154314031 box27679_14_gram27_run0_eq (run_from_eq row27679Orientation.signs 32 13 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064 box27679_14_gram27_run32_eq (box27679_14_gram27_run64_eq))

def box27679_14_gram27 : Tree 12 := .close 77 0x7062768170816081805185ba86b9b598b596a8956195819398539843854380435481957185baa8b784a7b596b7817581a97195717561a4517541a4b085baa8b7a187a06581939853b781508185baa8b7b596b196a6956195b064b593859381939843b643b04360435091b78195717561974153419840b740b19661946094b084b36464935493b1939143b0439043804353417041643154314031
private theorem box27679_14_gram27_checked : box27679_14_gram27.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram26_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram27_run (by decide +kernel)

private def box27679_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram26_right.bind (run row27679Orientation.signs 5 0xb384b193914390438043))).map Grid.toRows)
private def box27679_14_gram28_run0 : Option (Grid 12) := box27679_14_gram28_run0Rows.map Grid.ofRows
private theorem box27679_14_gram28_run0_eq : (box27679_14_gram26_right.bind (run row27679Orientation.signs 5 0xb384b193914390438043)) = box27679_14_gram28_run0 := by decide +kernel

private theorem box27679_14_gram28_run : box27679_14_gram26_right.bind (run row27679Orientation.signs 5 0xb384b193914390438043) = box27679_14_gram28_run0 :=
  box27679_14_gram28_run0_eq

private def box27679_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram28_run0 0 0 1 7 (-71064988438253) false).map Grid.toRows)
private def box27679_14_gram28_left : Option (Grid 12) := box27679_14_gram28_leftRows.map Grid.ofRows
private theorem box27679_14_gram28_left_eq : splitChild? row27679Orientation.signs box27679_14_gram28_run0 0 0 1 7 (-71064988438253) false = box27679_14_gram28_left := by decide +kernel

private def box27679_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram28_run0 0 0 1 7 (-71064988438253) true).map Grid.toRows)
private def box27679_14_gram28_right : Option (Grid 12) := box27679_14_gram28_rightRows.map Grid.ofRows
private theorem box27679_14_gram28_right_eq : splitChild? row27679Orientation.signs box27679_14_gram28_run0 0 0 1 7 (-71064988438253) true = box27679_14_gram28_right := by decide +kernel

private def box27679_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram28_left.bind (run row27679Orientation.signs 7 0xa387a8b7b781a397b78397417341))).map Grid.toRows)
private def box27679_14_gram29_run0 : Option (Grid 12) := box27679_14_gram29_run0Rows.map Grid.ofRows
private theorem box27679_14_gram29_run0_eq : (box27679_14_gram28_left.bind (run row27679Orientation.signs 7 0xa387a8b7b781a397b78397417341)) = box27679_14_gram29_run0 := by decide +kernel

private theorem box27679_14_gram29_run : box27679_14_gram28_left.bind (run row27679Orientation.signs 7 0xa387a8b7b781a397b78397417341) = box27679_14_gram29_run0 :=
  box27679_14_gram29_run0_eq

private def box27679_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram29_run0 0 0 3 4 (119413623515811) false).map Grid.toRows)
private def box27679_14_gram29_left : Option (Grid 12) := box27679_14_gram29_leftRows.map Grid.ofRows
private theorem box27679_14_gram29_left_eq : splitChild? row27679Orientation.signs box27679_14_gram29_run0 0 0 3 4 (119413623515811) false = box27679_14_gram29_left := by decide +kernel

private def box27679_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram29_run0 0 0 3 4 (119413623515811) true).map Grid.toRows)
private def box27679_14_gram29_right : Option (Grid 12) := box27679_14_gram29_rightRows.map Grid.ofRows
private theorem box27679_14_gram29_right_eq : splitChild? row27679Orientation.signs box27679_14_gram29_run0 0 0 3 4 (119413623515811) true = box27679_14_gram29_right := by decide +kernel

private def box27679_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram29_left.bind (run row27679Orientation.signs 32 0x406360727681648170516031503186b963b975a953a950a961a5a695b384a1938193a953985398439571847185baa387a187a087b596a8958695a39575a3b59385938193a97398439871957184719741534185a7a387b36475a364935493817380737563b64391437541734153417041643154314031))).map Grid.toRows)
private def box27679_14_gram30_run0 : Option (Grid 12) := box27679_14_gram30_run0Rows.map Grid.ofRows
private theorem box27679_14_gram30_run0_eq : (box27679_14_gram29_left.bind (run row27679Orientation.signs 32 0x406360727681648170516031503186b963b975a953a950a961a5a695b384a1938193a953985398439571847185baa387a187a087b596a8958695a39575a3b59385938193a97398439871957184719741534185a7a387b36475a364935493817380737563b64391437541734153417041643154314031)) = box27679_14_gram30_run0 := by decide +kernel

private def box27679_14_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram30_run0.bind (run row27679Orientation.signs 27 0x406360727681648170516031503186b963b975a953a950a961a5a695b384a1938193a953985398439571847185baa387a187a087b596))).map Grid.toRows)
private def box27679_14_gram30_run32 : Option (Grid 12) := box27679_14_gram30_run32Rows.map Grid.ofRows
private theorem box27679_14_gram30_run32_eq : (box27679_14_gram30_run0.bind (run row27679Orientation.signs 27 0x406360727681648170516031503186b963b975a953a950a961a5a695b384a1938193a953985398439571847185baa387a187a087b596)) = box27679_14_gram30_run32 := by decide +kernel

private theorem box27679_14_gram30_run : box27679_14_gram29_left.bind (run row27679Orientation.signs 59 0x406360727681648170516031503186b963b975a953a950a961a5a695b384a1938193a953985398439571847185baa387a187a087b596a8958695a39575a3b59385938193a97398439871957184719741534185a7a387b36475a364935493817380737563b64391437541734153417041643154314031) = box27679_14_gram30_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0x406360727681648170516031503186b963b975a953a950a961a5a695b384a1938193a953985398439571847185baa387a187a087b596a8958695a39575a3b59385938193a97398439871957184719741534185a7a387b36475a364935493817380737563b64391437541734153417041643154314031 box27679_14_gram30_run0_eq (box27679_14_gram30_run32_eq)

def box27679_14_gram30 : Tree 12 := .close 59 0x406360727681648170516031503186b963b975a953a950a961a5a695b384a1938193a953985398439571847185baa387a187a087b596a8958695a39575a3b59385938193a97398439871957184719741534185a7a387b36475a364935493817380737563b64391437541734153417041643154314031
private theorem box27679_14_gram30_checked : box27679_14_gram30.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram30_run (by decide +kernel)

private def box27679_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram29_right.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197a387a187a695a8b4a074b193a1938193a9739873a4535091b781987195715471974190317031a387b38475a3a673a47381738073756391438043734170414031))).map Grid.toRows)
private def box27679_14_gram31_run0 : Option (Grid 12) := box27679_14_gram31_run0Rows.map Grid.ofRows
private theorem box27679_14_gram31_run0_eq : (box27679_14_gram29_right.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197a387a187a695a8b4a074b193a1938193a9739873a4535091b781987195715471974190317031a387b38475a3a673a47381738073756391438043734170414031)) = box27679_14_gram31_run0 := by decide +kernel

private def box27679_14_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram31_run0.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197))).map Grid.toRows)
private def box27679_14_gram31_run32 : Option (Grid 12) := box27679_14_gram31_run32Rows.map Grid.ofRows
private theorem box27679_14_gram31_run32_eq : (box27679_14_gram31_run0.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197)) = box27679_14_gram31_run32 := by decide +kernel

private def box27679_14_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram31_run32.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7))).map Grid.toRows)
private def box27679_14_gram31_run64 : Option (Grid 12) := box27679_14_gram31_run64Rows.map Grid.ofRows
private theorem box27679_14_gram31_run64_eq : (box27679_14_gram31_run32.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7)) = box27679_14_gram31_run64 := by decide +kernel

private def box27679_14_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram31_run64.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b084))).map Grid.toRows)
private def box27679_14_gram31_run96 : Option (Grid 12) := box27679_14_gram31_run96Rows.map Grid.ofRows
private theorem box27679_14_gram31_run96_eq : (box27679_14_gram31_run64.bind (run row27679Orientation.signs 32 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b084)) = box27679_14_gram31_run96 := by decide +kernel

private def box27679_14_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram31_run96.bind (run row27679Orientation.signs 6 0x8630861063b960b980b4b384))).map Grid.toRows)
private def box27679_14_gram31_run128 : Option (Grid 12) := box27679_14_gram31_run128Rows.map Grid.ofRows
private theorem box27679_14_gram31_run128_eq : (box27679_14_gram31_run96.bind (run row27679Orientation.signs 6 0x8630861063b960b980b4b384)) = box27679_14_gram31_run128 := by decide +kernel

private theorem box27679_14_gram31_run : box27679_14_gram29_right.bind (run row27679Orientation.signs 134 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197a387a187a695a8b4a074b193a1938193a9739873a4535091b781987195715471974190317031a387b38475a3a673a47381738073756391438043734170414031) = box27679_14_gram31_run128 :=
  run_from_eq row27679Orientation.signs 32 102 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197a387a187a695a8b4a074b193a1938193a9739873a4535091b781987195715471974190317031a387b38475a3a673a47381738073756391438043734170414031 box27679_14_gram31_run0_eq (run_from_eq row27679Orientation.signs 32 70 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197 box27679_14_gram31_run32_eq (run_from_eq row27679Orientation.signs 32 38 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7 box27679_14_gram31_run64_eq (run_from_eq row27679Orientation.signs 32 6 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b084 box27679_14_gram31_run96_eq (box27679_14_gram31_run128_eq))))

def box27679_14_gram31 : Tree 12 := .close 134 0x8630861063b960b980b4b384b0648043607276817051b490b640b34086b984a761a5b084b06481939853a6539843804360727681758164817051a49085ba86b984a7a187a08761a5b584b08475a3819398539843b6438043a87185715471a451805153415041a49085ba84a7a187a08775a3a1938193a87398438043b5715471a45170515341a490b5a984a7a1878695a395a09575a3a1938193a073a9539843b781857184715471a4515341a490a387a187a087a395a095b18475a38193a9739843a8718471a8b7a397a197a387a187a695a8b4a074b193a1938193a9739873a4535091b781987195715471974190317031a387b38475a3a673a47381738073756391438043734170414031
private theorem box27679_14_gram31_checked : box27679_14_gram31.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram31_run (by decide +kernel)

def box27679_14_gram29 : Tree 12 := .split 7 0xa387a8b7b781a397b78397417341 3 4 (119413623515811) box27679_14_gram30 box27679_14_gram31
private theorem box27679_14_gram29_checked : box27679_14_gram29.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram29_run box27679_14_gram29_left_eq box27679_14_gram29_right_eq box27679_14_gram30_checked box27679_14_gram31_checked

private def box27679_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram28_right.bind (run row27679Orientation.signs 31 0x75a3534185baa387a087a095a8b45043a971a4715471a187a8b475a3a471a097a387a1877031a8b7a397a197b59380737563b7819571b741974173417041))).map Grid.toRows)
private def box27679_14_gram32_run0 : Option (Grid 12) := box27679_14_gram32_run0Rows.map Grid.ofRows
private theorem box27679_14_gram32_run0_eq : (box27679_14_gram28_right.bind (run row27679Orientation.signs 31 0x75a3534185baa387a087a095a8b45043a971a4715471a187a8b475a3a471a097a387a1877031a8b7a397a197b59380737563b7819571b741974173417041)) = box27679_14_gram32_run0 := by decide +kernel

private theorem box27679_14_gram32_run : box27679_14_gram28_right.bind (run row27679Orientation.signs 31 0x75a3534185baa387a087a095a8b45043a971a4715471a187a8b475a3a471a097a387a1877031a8b7a397a197b59380737563b7819571b741974173417041) = box27679_14_gram32_run0 :=
  box27679_14_gram32_run0_eq

private def box27679_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram32_run0 0 0 3 4 (119413623515811) false).map Grid.toRows)
private def box27679_14_gram32_left : Option (Grid 12) := box27679_14_gram32_leftRows.map Grid.ofRows
private theorem box27679_14_gram32_left_eq : splitChild? row27679Orientation.signs box27679_14_gram32_run0 0 0 3 4 (119413623515811) false = box27679_14_gram32_left := by decide +kernel

private def box27679_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_14_gram32_run0 0 0 3 4 (119413623515811) true).map Grid.toRows)
private def box27679_14_gram32_right : Option (Grid 12) := box27679_14_gram32_rightRows.map Grid.ofRows
private theorem box27679_14_gram32_right_eq : splitChild? row27679Orientation.signs box27679_14_gram32_run0 0 0 3 4 (119413623515811) true = box27679_14_gram32_right := by decide +kernel

private def box27679_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram32_left.bind (run row27679Orientation.signs 32 0x706276816081705186b961a5869575a3a1938193a95398539843804385ba84a7a387b596a695a395b593a8736043a971a87198719571a4719741a490a840a197a387a187a087a895a395a095a97381739843b643914390438043857173415341704164314031a490))).map Grid.toRows)
private def box27679_14_gram33_run0 : Option (Grid 12) := box27679_14_gram33_run0Rows.map Grid.ofRows
private theorem box27679_14_gram33_run0_eq : (box27679_14_gram32_left.bind (run row27679Orientation.signs 32 0x706276816081705186b961a5869575a3a1938193a95398539843804385ba84a7a387b596a695a395b593a8736043a971a87198719571a4719741a490a840a197a387a187a087a895a395a095a97381739843b643914390438043857173415341704164314031a490)) = box27679_14_gram33_run0 := by decide +kernel

private def box27679_14_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram33_run0.bind (run row27679Orientation.signs 20 0x706276816081705186b961a5869575a3a1938193a95398539843804385ba84a7a387b596a695a395))).map Grid.toRows)
private def box27679_14_gram33_run32 : Option (Grid 12) := box27679_14_gram33_run32Rows.map Grid.ofRows
private theorem box27679_14_gram33_run32_eq : (box27679_14_gram33_run0.bind (run row27679Orientation.signs 20 0x706276816081705186b961a5869575a3a1938193a95398539843804385ba84a7a387b596a695a395)) = box27679_14_gram33_run32 := by decide +kernel

private theorem box27679_14_gram33_run : box27679_14_gram32_left.bind (run row27679Orientation.signs 52 0x706276816081705186b961a5869575a3a1938193a95398539843804385ba84a7a387b596a695a395b593a8736043a971a87198719571a4719741a490a840a197a387a187a087a895a395a095a97381739843b643914390438043857173415341704164314031a490) = box27679_14_gram33_run32 :=
  run_from_eq row27679Orientation.signs 32 20 0x706276816081705186b961a5869575a3a1938193a95398539843804385ba84a7a387b596a695a395b593a8736043a971a87198719571a4719741a490a840a197a387a187a087a895a395a095a97381739843b643914390438043857173415341704164314031a490 box27679_14_gram33_run0_eq (box27679_14_gram33_run32_eq)

def box27679_14_gram33 : Tree 12 := .close 52 0x706276816081705186b961a5869575a3a1938193a95398539843804385ba84a7a387b596a695a395b593a8736043a971a87198719571a4719741a490a840a197a387a187a087a895a395a095a97381739843b643914390438043857173415341704164314031a490
private theorem box27679_14_gram33_checked : box27679_14_gram33.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box27679_14_gram33_run (by decide +kernel)

private def box27679_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram32_right.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b1938193a9738573a043987195718571a47197419031a49085baa387a187a087a895a095a175b38475a3a973817380739843b6439143904380438571734170414031))).map Grid.toRows)
private def box27679_14_gram34_run0 : Option (Grid 12) := box27679_14_gram34_run0Rows.map Grid.ofRows
private theorem box27679_14_gram34_run0_eq : (box27679_14_gram32_right.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b1938193a9738573a043987195718571a47197419031a49085baa387a187a087a895a095a175b38475a3a973817380739843b6439143904380438571734170414031)) = box27679_14_gram34_run0 := by decide +kernel

private def box27679_14_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram34_run0.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b193))).map Grid.toRows)
private def box27679_14_gram34_run32 : Option (Grid 12) := box27679_14_gram34_run32Rows.map Grid.ofRows
private theorem box27679_14_gram34_run32_eq : (box27679_14_gram34_run0.bind (run row27679Orientation.signs 32 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b193)) = box27679_14_gram34_run32 := by decide +kernel

private def box27679_14_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_14_gram34_run32.bind (run row27679Orientation.signs 26 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695))).map Grid.toRows)
private def box27679_14_gram34_run64 : Option (Grid 12) := box27679_14_gram34_run64Rows.map Grid.ofRows
private theorem box27679_14_gram34_run64_eq : (box27679_14_gram34_run32.bind (run row27679Orientation.signs 26 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695)) = box27679_14_gram34_run64 := by decide +kernel

private theorem box27679_14_gram34_run : box27679_14_gram32_right.bind (run row27679Orientation.signs 90 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b1938193a9738573a043987195718571a47197419031a49085baa387a187a087a895a095a175b38475a3a973817380739843b6439143904380438571734170414031) = box27679_14_gram34_run64 :=
  run_from_eq row27679Orientation.signs 32 58 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b1938193a9738573a043987195718571a47197419031a49085baa387a187a087a895a095a175b38475a3a973817380739843b6439143904380438571734170414031 box27679_14_gram34_run0_eq (run_from_eq row27679Orientation.signs 32 26 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b193 box27679_14_gram34_run32_eq (box27679_14_gram34_run64_eq))

def box27679_14_gram34 : Tree 12 := .close 90 0x1063607276816081705186b963b961a5b384a17481939853a65398438043b68175818471a49085ba86b9b5a984a7a18761a58695a09581939843a971a871b5718571a471a49085ba84a7a187a095a17475a381939843a043b781a971a871a471a49084a7a197a387a187a895a695a395a095b1938193a9738573a043987195718571a47197419031a49085baa387a187a087a895a095a175b38475a3a973817380739843b6439143904380438571734170414031
private theorem box27679_14_gram34_checked : box27679_14_gram34.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram32_right = true :=
  Tree.checkToFrom_close_eq box27679_14_gram34_run (by decide +kernel)

def box27679_14_gram32 : Tree 12 := .split 31 0x75a3534185baa387a087a095a8b45043a971a4715471a187a8b475a3a471a097a387a1877031a8b7a397a197b59380737563b7819571b741974173417041 3 4 (119413623515811) box27679_14_gram33 box27679_14_gram34
private theorem box27679_14_gram32_checked : box27679_14_gram32.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram28_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram32_run box27679_14_gram32_left_eq box27679_14_gram32_right_eq box27679_14_gram33_checked box27679_14_gram34_checked

def box27679_14_gram28 : Tree 12 := .split 5 0xb384b193914390438043 1 7 (-71064988438253) box27679_14_gram29 box27679_14_gram32
private theorem box27679_14_gram28_checked : box27679_14_gram28.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram26_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram28_run box27679_14_gram28_left_eq box27679_14_gram28_right_eq box27679_14_gram29_checked box27679_14_gram32_checked

def box27679_14_gram26 : Tree 12 := .split 0 0x0 3 4 (112240209801889) box27679_14_gram27 box27679_14_gram28
private theorem box27679_14_gram26_checked : box27679_14_gram26.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram26_run box27679_14_gram26_left_eq box27679_14_gram26_right_eq box27679_14_gram27_checked box27679_14_gram28_checked

def box27679_14_gram18 : Tree 12 := .split 4 0xb083b36480434031 1 7 (-79522313674161) box27679_14_gram19 box27679_14_gram26
private theorem box27679_14_gram18_checked : box27679_14_gram18.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box27679_14_gram18_run box27679_14_gram18_left_eq box27679_14_gram18_right_eq box27679_14_gram19_checked box27679_14_gram26_checked

def box27679_14_gram16 : Tree 12 := .split 0 0x0 3 4 (97893382374046) box27679_14_gram17 box27679_14_gram18
theorem box27679_14_gram16_checked : box27679_14_gram16.checkToFrom row27679Orientation.signs (fun _ => false) box27679_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box27679_14_gram16_run box27679_14_gram16_left_eq box27679_14_gram16_right_eq box27679_14_gram17_checked box27679_14_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
