module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram3052_run : box27686_31_gram3051_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3051_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3051_left

private def box27686_31_gram3052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3051_left 0 0 1 10 (131267027983804) false).map Grid.toRows)
private def box27686_31_gram3052_left : Option (Grid 12) := box27686_31_gram3052_leftRows.map Grid.ofRows
private theorem box27686_31_gram3052_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3051_left 0 0 1 10 (131267027983804) false = box27686_31_gram3052_left := by decide +kernel

private def box27686_31_gram3052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3051_left 0 0 1 10 (131267027983804) true).map Grid.toRows)
private def box27686_31_gram3052_right : Option (Grid 12) := box27686_31_gram3052_rightRows.map Grid.ofRows
private theorem box27686_31_gram3052_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3051_left 0 0 1 10 (131267027983804) true = box27686_31_gram3052_right := by decide +kernel

private theorem box27686_31_gram3053_run : box27686_31_gram3052_left.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram3052_left :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram3052_left

private def box27686_31_gram3053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3052_left 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram3053_left : Option (Grid 12) := box27686_31_gram3053_leftRows.map Grid.ofRows
private theorem box27686_31_gram3053_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3052_left 0 0 1 7 (-84797596348971) false = box27686_31_gram3053_left := by decide +kernel

private def box27686_31_gram3053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3052_left 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram3053_right : Option (Grid 12) := box27686_31_gram3053_rightRows.map Grid.ofRows
private theorem box27686_31_gram3053_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3052_left 0 0 1 7 (-84797596348971) true = box27686_31_gram3053_right := by decide +kernel

private def box27686_31_gram3054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3053_left.bind (run row27686Orientation.signs 32 0x978387a187a08073765387a06320807387a3a341602181939143435198a03270a94098402130a07380735471a05170514031327084a787a3507375a184a1a471a3714371327175317031))).map Grid.toRows)
private def box27686_31_gram3054_run0 : Option (Grid 12) := box27686_31_gram3054_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3054_run0_eq : (box27686_31_gram3053_left.bind (run row27686Orientation.signs 32 0x978387a187a08073765387a06320807387a3a341602181939143435198a03270a94098402130a07380735471a05170514031327084a787a3507375a184a1a471a3714371327175317031)) = box27686_31_gram3054_run0 := by decide +kernel

private def box27686_31_gram3054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3054_run0.bind (run row27686Orientation.signs 5 0x978387a187a080737653))).map Grid.toRows)
private def box27686_31_gram3054_run32 : Option (Grid 12) := box27686_31_gram3054_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3054_run32_eq : (box27686_31_gram3054_run0.bind (run row27686Orientation.signs 5 0x978387a187a080737653)) = box27686_31_gram3054_run32 := by decide +kernel

private theorem box27686_31_gram3054_run : box27686_31_gram3053_left.bind (run row27686Orientation.signs 37 0x978387a187a08073765387a06320807387a3a341602181939143435198a03270a94098402130a07380735471a05170514031327084a787a3507375a184a1a471a3714371327175317031) = box27686_31_gram3054_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x978387a187a08073765387a06320807387a3a341602181939143435198a03270a94098402130a07380735471a05170514031327084a787a3507375a184a1a471a3714371327175317031 box27686_31_gram3054_run0_eq (box27686_31_gram3054_run32_eq)

private def box27686_31_gram3054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3054_run32 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3054_left : Option (Grid 12) := box27686_31_gram3054_leftRows.map Grid.ofRows
private theorem box27686_31_gram3054_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3054_run32 0 0 3 7 (74960377582070) false = box27686_31_gram3054_left := by decide +kernel

private def box27686_31_gram3054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3054_run32 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3054_right : Option (Grid 12) := box27686_31_gram3054_rightRows.map Grid.ofRows
private theorem box27686_31_gram3054_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3054_run32 0 0 3 7 (74960377582070) true = box27686_31_gram3054_right := by decide +kernel

private def box27686_31_gram3055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3054_left.bind (run row27686Orientation.signs 13 0x87a1873181939873917397319174978387a18193917391434371))).map Grid.toRows)
private def box27686_31_gram3055_run0 : Option (Grid 12) := box27686_31_gram3055_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3055_run0_eq : (box27686_31_gram3054_left.bind (run row27686Orientation.signs 13 0x87a1873181939873917397319174978387a18193917391434371)) = box27686_31_gram3055_run0 := by decide +kernel

private theorem box27686_31_gram3055_run : box27686_31_gram3054_left.bind (run row27686Orientation.signs 13 0x87a1873181939873917397319174978387a18193917391434371) = box27686_31_gram3055_run0 :=
  box27686_31_gram3055_run0_eq

def box27686_31_gram3055 : Tree 12 := .close 13 0x87a1873181939873917397319174978387a18193917391434371
private theorem box27686_31_gram3055_checked : box27686_31_gram3055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3054_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3055_run (by decide +kernel)

private def box27686_31_gram3056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3054_right.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b89675617585a4a08495749783967386738573a27352738073984363529571a351762187a084a0a48096703270615097402130849352739173a07380736073507376325471a3716371537143713271705175317031))).map Grid.toRows)
private def box27686_31_gram3056_run0 : Option (Grid 12) := box27686_31_gram3056_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3056_run0_eq : (box27686_31_gram3054_right.bind (run row27686Orientation.signs 32 0x85628261862182a086b996b89675617585a4a08495749783967386738573a27352738073984363529571a351762187a084a0a48096703270615097402130849352739173a07380736073507376325471a3716371537143713271705175317031)) = box27686_31_gram3056_run0 := by decide +kernel

private def box27686_31_gram3056_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3056_run0.bind (run row27686Orientation.signs 16 0x85628261862182a086b996b89675617585a4a08495749783967386738573a273))).map Grid.toRows)
private def box27686_31_gram3056_run32 : Option (Grid 12) := box27686_31_gram3056_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3056_run32_eq : (box27686_31_gram3056_run0.bind (run row27686Orientation.signs 16 0x85628261862182a086b996b89675617585a4a08495749783967386738573a273)) = box27686_31_gram3056_run32 := by decide +kernel

private theorem box27686_31_gram3056_run : box27686_31_gram3054_right.bind (run row27686Orientation.signs 48 0x85628261862182a086b996b89675617585a4a08495749783967386738573a27352738073984363529571a351762187a084a0a48096703270615097402130849352739173a07380736073507376325471a3716371537143713271705175317031) = box27686_31_gram3056_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x85628261862182a086b996b89675617585a4a08495749783967386738573a27352738073984363529571a351762187a084a0a48096703270615097402130849352739173a07380736073507376325471a3716371537143713271705175317031 box27686_31_gram3056_run0_eq (box27686_31_gram3056_run32_eq)

def box27686_31_gram3056 : Tree 12 := .close 48 0x85628261862182a086b996b89675617585a4a08495749783967386738573a27352738073984363529571a351762187a084a0a48096703270615097402130849352739173a07380736073507376325471a3716371537143713271705175317031
private theorem box27686_31_gram3056_checked : box27686_31_gram3056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3054_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3056_run (by decide +kernel)

def box27686_31_gram3054 : Tree 12 := .split 37 0x978387a187a08073765387a06320807387a3a341602181939143435198a03270a94098402130a07380735471a05170514031327084a787a3507375a184a1a471a3714371327175317031 3 7 (74960377582070) box27686_31_gram3055 box27686_31_gram3056
private theorem box27686_31_gram3054_checked : box27686_31_gram3054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3053_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3054_run box27686_31_gram3054_left_eq box27686_31_gram3054_right_eq box27686_31_gram3055_checked box27686_31_gram3056_checked

private def box27686_31_gram3057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3053_right.bind (run row27686Orientation.signs 17 0x984084a08493a051984080737051403184a787a3507375a1a471a371537143717031))).map Grid.toRows)
private def box27686_31_gram3057_run0 : Option (Grid 12) := box27686_31_gram3057_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3057_run0_eq : (box27686_31_gram3053_right.bind (run row27686Orientation.signs 17 0x984084a08493a051984080737051403184a787a3507375a1a471a371537143717031)) = box27686_31_gram3057_run0 := by decide +kernel

private theorem box27686_31_gram3057_run : box27686_31_gram3053_right.bind (run row27686Orientation.signs 17 0x984084a08493a051984080737051403184a787a3507375a1a471a371537143717031) = box27686_31_gram3057_run0 :=
  box27686_31_gram3057_run0_eq

private def box27686_31_gram3057_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3057_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3057_left : Option (Grid 12) := box27686_31_gram3057_leftRows.map Grid.ofRows
private theorem box27686_31_gram3057_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3057_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3057_left := by decide +kernel

private def box27686_31_gram3057_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3057_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3057_right : Option (Grid 12) := box27686_31_gram3057_rightRows.map Grid.ofRows
private theorem box27686_31_gram3057_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3057_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3057_right := by decide +kernel

private def box27686_31_gram3058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3057_left.bind (run row27686Orientation.signs 32 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b39891749783807387a190319840819391738741903184a091749783807387a181939173978352732173637287a14031327084938193a0739143a371537143717031))).map Grid.toRows)
private def box27686_31_gram3058_run0 : Option (Grid 12) := box27686_31_gram3058_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3058_run0_eq : (box27686_31_gram3057_left.bind (run row27686Orientation.signs 32 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b39891749783807387a190319840819391738741903184a091749783807387a181939173978352732173637287a14031327084938193a0739143a371537143717031)) = box27686_31_gram3058_run0 := by decide +kernel

private def box27686_31_gram3058_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3058_run0.bind (run row27686Orientation.signs 32 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b398))).map Grid.toRows)
private def box27686_31_gram3058_run32 : Option (Grid 12) := box27686_31_gram3058_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3058_run32_eq : (box27686_31_gram3058_run0.bind (run row27686Orientation.signs 32 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b398)) = box27686_31_gram3058_run32 := by decide +kernel

private def box27686_31_gram3058_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3058_run32.bind (run row27686Orientation.signs 6 0x76b3b763b75376535372b562))).map Grid.toRows)
private def box27686_31_gram3058_run64 : Option (Grid 12) := box27686_31_gram3058_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3058_run64_eq : (box27686_31_gram3058_run32.bind (run row27686Orientation.signs 6 0x76b3b763b75376535372b562)) = box27686_31_gram3058_run64 := by decide +kernel

private theorem box27686_31_gram3058_run : box27686_31_gram3057_left.bind (run row27686Orientation.signs 70 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b39891749783807387a190319840819391738741903184a091749783807387a181939173978352732173637287a14031327084938193a0739143a371537143717031) = box27686_31_gram3058_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b39891749783807387a190319840819391738741903184a091749783807387a181939173978352732173637287a14031327084938193a0739143a371537143717031 box27686_31_gram3058_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b398 box27686_31_gram3058_run32_eq (box27686_31_gram3058_run64_eq))

def box27686_31_gram3058 : Tree 12 := .close 70 0x76b3b763b75376535372b56263527532b781b281b398b19852b6879381939873b281b5719731b198b184917497839873827387a184a1b78197418741b198b7938193b183917384a09840b39891749783807387a190319840819391738741903184a091749783807387a181939173978352732173637287a14031327084938193a0739143a371537143717031
private theorem box27686_31_gram3058_checked : box27686_31_gram3058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3057_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3058_run (by decide +kernel)

private def box27686_31_gram3059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3057_right.bind (run row27686Orientation.signs 14 0x97402130978363724031327084938193914363715371437132717031))).map Grid.toRows)
private def box27686_31_gram3059_run0 : Option (Grid 12) := box27686_31_gram3059_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3059_run0_eq : (box27686_31_gram3057_right.bind (run row27686Orientation.signs 14 0x97402130978363724031327084938193914363715371437132717031)) = box27686_31_gram3059_run0 := by decide +kernel

private theorem box27686_31_gram3059_run : box27686_31_gram3057_right.bind (run row27686Orientation.signs 14 0x97402130978363724031327084938193914363715371437132717031) = box27686_31_gram3059_run0 :=
  box27686_31_gram3059_run0_eq

private def box27686_31_gram3059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3059_run0 0 0 1 10 (125664754436259) false).map Grid.toRows)
private def box27686_31_gram3059_left : Option (Grid 12) := box27686_31_gram3059_leftRows.map Grid.ofRows
private theorem box27686_31_gram3059_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3059_run0 0 0 1 10 (125664754436259) false = box27686_31_gram3059_left := by decide +kernel

private def box27686_31_gram3059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3059_run0 0 0 1 10 (125664754436259) true).map Grid.toRows)
private def box27686_31_gram3059_right : Option (Grid 12) := box27686_31_gram3059_rightRows.map Grid.ofRows
private theorem box27686_31_gram3059_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3059_run0 0 0 1 10 (125664754436259) true = box27686_31_gram3059_right := by decide +kernel

private def box27686_31_gram3060_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3059_left.bind (run row27686Orientation.signs 9 0x9174978387a18731819391739174978387a1))).map Grid.toRows)
private def box27686_31_gram3060_run0 : Option (Grid 12) := box27686_31_gram3060_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3060_run0_eq : (box27686_31_gram3059_left.bind (run row27686Orientation.signs 9 0x9174978387a18731819391739174978387a1)) = box27686_31_gram3060_run0 := by decide +kernel

private theorem box27686_31_gram3060_run : box27686_31_gram3059_left.bind (run row27686Orientation.signs 9 0x9174978387a18731819391739174978387a1) = box27686_31_gram3060_run0 :=
  box27686_31_gram3060_run0_eq

def box27686_31_gram3060 : Tree 12 := .close 9 0x9174978387a18731819391739174978387a1
private theorem box27686_31_gram3060_checked : box27686_31_gram3060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3059_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3060_run (by decide +kernel)

private def box27686_31_gram3061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3059_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586217621213086b996b8617596a38273635276328621a9803270984061a582735273a653765395436352957153717051874184a0a940a67597835273a073807387a175a154a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3061_run0 : Option (Grid 12) := box27686_31_gram3061_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3061_run0_eq : (box27686_31_gram3059_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637586217621213086b996b8617596a38273635276328621a9803270984061a582735273a653765395436352957153717051874184a0a940a67597835273a073807387a175a154a1a471a371a051)) = box27686_31_gram3061_run0 := by decide +kernel

private def box27686_31_gram3061_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3061_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b69675637586217621213086b996b86175))).map Grid.toRows)
private def box27686_31_gram3061_run32 : Option (Grid 12) := box27686_31_gram3061_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3061_run32_eq : (box27686_31_gram3061_run0.bind (run row27686Orientation.signs 12 0x63b996b8b39898b69675637586217621213086b996b86175)) = box27686_31_gram3061_run32 := by decide +kernel

private theorem box27686_31_gram3061_run : box27686_31_gram3059_right.bind (run row27686Orientation.signs 44 0x63b996b8b39898b69675637586217621213086b996b8617596a38273635276328621a9803270984061a582735273a653765395436352957153717051874184a0a940a67597835273a073807387a175a154a1a471a371a051) = box27686_31_gram3061_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x63b996b8b39898b69675637586217621213086b996b8617596a38273635276328621a9803270984061a582735273a653765395436352957153717051874184a0a940a67597835273a073807387a175a154a1a471a371a051 box27686_31_gram3061_run0_eq (box27686_31_gram3061_run32_eq)

def box27686_31_gram3061 : Tree 12 := .close 44 0x63b996b8b39898b69675637586217621213086b996b8617596a38273635276328621a9803270984061a582735273a653765395436352957153717051874184a0a940a67597835273a073807387a175a154a1a471a371a051
private theorem box27686_31_gram3061_checked : box27686_31_gram3061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3059_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3061_run (by decide +kernel)

def box27686_31_gram3059 : Tree 12 := .split 14 0x97402130978363724031327084938193914363715371437132717031 1 10 (125664754436259) box27686_31_gram3060 box27686_31_gram3061
private theorem box27686_31_gram3059_checked : box27686_31_gram3059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3057_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3059_run box27686_31_gram3059_left_eq box27686_31_gram3059_right_eq box27686_31_gram3060_checked box27686_31_gram3061_checked

def box27686_31_gram3057 : Tree 12 := .split 17 0x984084a08493a051984080737051403184a787a3507375a1a471a371537143717031 3 7 (74960377582070) box27686_31_gram3058 box27686_31_gram3059
private theorem box27686_31_gram3057_checked : box27686_31_gram3057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3053_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3057_run box27686_31_gram3057_left_eq box27686_31_gram3057_right_eq box27686_31_gram3058_checked box27686_31_gram3059_checked

def box27686_31_gram3053 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram3054 box27686_31_gram3057
private theorem box27686_31_gram3053_checked : box27686_31_gram3053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3052_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3053_run box27686_31_gram3053_left_eq box27686_31_gram3053_right_eq box27686_31_gram3054_checked box27686_31_gram3057_checked

private def box27686_31_gram3062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3052_right.bind (run row27686Orientation.signs 3 0x5073705175a1))).map Grid.toRows)
private def box27686_31_gram3062_run0 : Option (Grid 12) := box27686_31_gram3062_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3062_run0_eq : (box27686_31_gram3052_right.bind (run row27686Orientation.signs 3 0x5073705175a1)) = box27686_31_gram3062_run0 := by decide +kernel

private theorem box27686_31_gram3062_run : box27686_31_gram3052_right.bind (run row27686Orientation.signs 3 0x5073705175a1) = box27686_31_gram3062_run0 :=
  box27686_31_gram3062_run0_eq

private def box27686_31_gram3062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3062_run0 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram3062_left : Option (Grid 12) := box27686_31_gram3062_leftRows.map Grid.ofRows
private theorem box27686_31_gram3062_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3062_run0 0 0 1 7 (-84797596348971) false = box27686_31_gram3062_left := by decide +kernel

private def box27686_31_gram3062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3062_run0 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram3062_right : Option (Grid 12) := box27686_31_gram3062_rightRows.map Grid.ofRows
private theorem box27686_31_gram3062_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3062_run0 0 0 1 7 (-84797596348971) true = box27686_31_gram3062_right := by decide +kernel

private def box27686_31_gram3063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3062_left.bind (run row27686Orientation.signs 32 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a675a375975375a1a47154716371537143713271705175317031))).map Grid.toRows)
private def box27686_31_gram3063_run0 : Option (Grid 12) := box27686_31_gram3063_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3063_run0_eq : (box27686_31_gram3062_left.bind (run row27686Orientation.signs 32 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a675a375975375a1a47154716371537143713271705175317031)) = box27686_31_gram3063_run0 := by decide +kernel

private def box27686_31_gram3063_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3063_run0.bind (run row27686Orientation.signs 32 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a940))).map Grid.toRows)
private def box27686_31_gram3063_run32 : Option (Grid 12) := box27686_31_gram3063_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3063_run32_eq : (box27686_31_gram3063_run0.bind (run row27686Orientation.signs 32 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a940)) = box27686_31_gram3063_run32 := by decide +kernel

private def box27686_31_gram3063_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3063_run32.bind (run row27686Orientation.signs 10 0x98b6984396718621762184a082a0974086b996b8))).map Grid.toRows)
private def box27686_31_gram3063_run64 : Option (Grid 12) := box27686_31_gram3063_run64Rows.map Grid.ofRows
private theorem box27686_31_gram3063_run64_eq : (box27686_31_gram3063_run32.bind (run row27686Orientation.signs 10 0x98b6984396718621762184a082a0974086b996b8)) = box27686_31_gram3063_run64 := by decide +kernel

private theorem box27686_31_gram3063_run : box27686_31_gram3062_left.bind (run row27686Orientation.signs 74 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a675a375975375a1a47154716371537143713271705175317031) = box27686_31_gram3063_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a675a375975375a1a47154716371537143713271705175317031 box27686_31_gram3063_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a940 box27686_31_gram3063_run32_eq (box27686_31_gram3063_run64_eq))

def box27686_31_gram3063 : Tree 12 := .close 74 0x98b6984396718621762184a082a0974086b996b861a5967580739843a6218621762187a084a082a0617596a38073762198a087a08193a27382738073954391436352615276329571a3514351403198a03270a94098409740213084a787a380a3527376539143637254715371a3514351a0517051503140313270a675a375975375a1a47154716371537143713271705175317031
private theorem box27686_31_gram3063_checked : box27686_31_gram3063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3062_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3063_run (by decide +kernel)

private def box27686_31_gram3064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3062_right.bind (run row27686Orientation.signs 6 0x70519741914375a1a4714371))).map Grid.toRows)
private def box27686_31_gram3064_run0 : Option (Grid 12) := box27686_31_gram3064_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3064_run0_eq : (box27686_31_gram3062_right.bind (run row27686Orientation.signs 6 0x70519741914375a1a4714371)) = box27686_31_gram3064_run0 := by decide +kernel

private theorem box27686_31_gram3064_run : box27686_31_gram3062_right.bind (run row27686Orientation.signs 6 0x70519741914375a1a4714371) = box27686_31_gram3064_run0 :=
  box27686_31_gram3064_run0_eq

private def box27686_31_gram3064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3064_run0 0 0 3 7 (74960377582070) false).map Grid.toRows)
private def box27686_31_gram3064_left : Option (Grid 12) := box27686_31_gram3064_leftRows.map Grid.ofRows
private theorem box27686_31_gram3064_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3064_run0 0 0 3 7 (74960377582070) false = box27686_31_gram3064_left := by decide +kernel

private def box27686_31_gram3064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3064_run0 0 0 3 7 (74960377582070) true).map Grid.toRows)
private def box27686_31_gram3064_right : Option (Grid 12) := box27686_31_gram3064_rightRows.map Grid.ofRows
private theorem box27686_31_gram3064_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3064_run0 0 0 3 7 (74960377582070) true = box27686_31_gram3064_right := by decide +kernel

private def box27686_31_gram3065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3064_left.bind (run row27686Orientation.signs 13 0x8493984021738073637250314031327084a787a3a37153717031))).map Grid.toRows)
private def box27686_31_gram3065_run0 : Option (Grid 12) := box27686_31_gram3065_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3065_run0_eq : (box27686_31_gram3064_left.bind (run row27686Orientation.signs 13 0x8493984021738073637250314031327084a787a3a37153717031)) = box27686_31_gram3065_run0 := by decide +kernel

private theorem box27686_31_gram3065_run : box27686_31_gram3064_left.bind (run row27686Orientation.signs 13 0x8493984021738073637250314031327084a787a3a37153717031) = box27686_31_gram3065_run0 :=
  box27686_31_gram3065_run0_eq

private def box27686_31_gram3065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3065_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3065_left : Option (Grid 12) := box27686_31_gram3065_leftRows.map Grid.ofRows
private theorem box27686_31_gram3065_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3065_run0 0 0 1 10 (136869301531349) false = box27686_31_gram3065_left := by decide +kernel

private def box27686_31_gram3065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3065_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3065_right : Option (Grid 12) := box27686_31_gram3065_rightRows.map Grid.ofRows
private theorem box27686_31_gram3065_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3065_run0 0 0 1 10 (136869301531349) true = box27686_31_gram3065_right := by decide +kernel

private def box27686_31_gram3066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3065_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b89675617596718621762184a021a0984061a597838273807387a19571a05187415031a62184a03270974061a5849381938073a6537653914390436352537170514031984084a743a787a3a273527375a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3066_run0 : Option (Grid 12) := box27686_31_gram3066_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3066_run0_eq : (box27686_31_gram3065_left.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b89675617596718621762184a021a0984061a597838273807387a19571a05187415031a62184a03270974061a5849381938073a6537653914390436352537170514031984084a743a787a3a273527375a1a471a371a051)) = box27686_31_gram3066_run0 := by decide +kernel

private def box27686_31_gram3066_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3066_run0.bind (run row27686Orientation.signs 18 0x98b6967186217621984086b996b89675617596718621762184a021a0984061a597838273))).map Grid.toRows)
private def box27686_31_gram3066_run32 : Option (Grid 12) := box27686_31_gram3066_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3066_run32_eq : (box27686_31_gram3066_run0.bind (run row27686Orientation.signs 18 0x98b6967186217621984086b996b89675617596718621762184a021a0984061a597838273)) = box27686_31_gram3066_run32 := by decide +kernel

private theorem box27686_31_gram3066_run : box27686_31_gram3065_left.bind (run row27686Orientation.signs 50 0x98b6967186217621984086b996b89675617596718621762184a021a0984061a597838273807387a19571a05187415031a62184a03270974061a5849381938073a6537653914390436352537170514031984084a743a787a3a273527375a1a471a371a051) = box27686_31_gram3066_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b6967186217621984086b996b89675617596718621762184a021a0984061a597838273807387a19571a05187415031a62184a03270974061a5849381938073a6537653914390436352537170514031984084a743a787a3a273527375a1a471a371a051 box27686_31_gram3066_run0_eq (box27686_31_gram3066_run32_eq)

def box27686_31_gram3066 : Tree 12 := .close 50 0x98b6967186217621984086b996b89675617596718621762184a021a0984061a597838273807387a19571a05187415031a62184a03270974061a5849381938073a6537653914390436352537170514031984084a743a787a3a273527375a1a471a371a051
private theorem box27686_31_gram3066_checked : box27686_31_gram3066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3065_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3066_run (by decide +kernel)

private def box27686_31_gram3067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3065_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a6218621762186b961a59675a621762121a0984061a5a27382739571a0515031a62184a03270974061a5849381938073a6537653984391439043635253717051403121a0984084a743a787a3a2735273a07375a182a1a471a371a051))).map Grid.toRows)
private def box27686_31_gram3067_run0 : Option (Grid 12) := box27686_31_gram3067_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3067_run0_eq : (box27686_31_gram3065_right.bind (run row27686Orientation.signs 32 0x8162826186b996b898b661a59671a6218621762186b961a59675a621762121a0984061a5a27382739571a0515031a62184a03270974061a5849381938073a6537653984391439043635253717051403121a0984084a743a787a3a2735273a07375a182a1a471a371a051)) = box27686_31_gram3067_run0 := by decide +kernel

private def box27686_31_gram3067_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3067_run0.bind (run row27686Orientation.signs 21 0x8162826186b996b898b661a59671a6218621762186b961a59675a621762121a0984061a5a27382739571))).map Grid.toRows)
private def box27686_31_gram3067_run32 : Option (Grid 12) := box27686_31_gram3067_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3067_run32_eq : (box27686_31_gram3067_run0.bind (run row27686Orientation.signs 21 0x8162826186b996b898b661a59671a6218621762186b961a59675a621762121a0984061a5a27382739571)) = box27686_31_gram3067_run32 := by decide +kernel

private theorem box27686_31_gram3067_run : box27686_31_gram3065_right.bind (run row27686Orientation.signs 53 0x8162826186b996b898b661a59671a6218621762186b961a59675a621762121a0984061a5a27382739571a0515031a62184a03270974061a5849381938073a6537653984391439043635253717051403121a0984084a743a787a3a2735273a07375a182a1a471a371a051) = box27686_31_gram3067_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x8162826186b996b898b661a59671a6218621762186b961a59675a621762121a0984061a5a27382739571a0515031a62184a03270974061a5849381938073a6537653984391439043635253717051403121a0984084a743a787a3a2735273a07375a182a1a471a371a051 box27686_31_gram3067_run0_eq (box27686_31_gram3067_run32_eq)

def box27686_31_gram3067 : Tree 12 := .close 53 0x8162826186b996b898b661a59671a6218621762186b961a59675a621762121a0984061a5a27382739571a0515031a62184a03270974061a5849381938073a6537653984391439043635253717051403121a0984084a743a787a3a2735273a07375a182a1a471a371a051
private theorem box27686_31_gram3067_checked : box27686_31_gram3067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3065_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3067_run (by decide +kernel)

def box27686_31_gram3065 : Tree 12 := .split 13 0x8493984021738073637250314031327084a787a3a37153717031 1 10 (136869301531349) box27686_31_gram3066 box27686_31_gram3067
private theorem box27686_31_gram3065_checked : box27686_31_gram3065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3064_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3065_run box27686_31_gram3065_left_eq box27686_31_gram3065_right_eq box27686_31_gram3066_checked box27686_31_gram3067_checked

private def box27686_31_gram3068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3064_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a621819361529840974021308493a273527380739143503140313270984084a743a787a3807376536372a371537132717051753170313270))).map Grid.toRows)
private def box27686_31_gram3068_run0 : Option (Grid 12) := box27686_31_gram3068_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3068_run0_eq : (box27686_31_gram3064_right.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a5a621819361529840974021308493a273527380739143503140313270984084a743a787a3807376536372a371537132717051753170313270)) = box27686_31_gram3068_run0 := by decide +kernel

private def box27686_31_gram3068_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3068_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_31_gram3068_run32 : Option (Grid 12) := box27686_31_gram3068_run32Rows.map Grid.ofRows
private theorem box27686_31_gram3068_run32_eq : (box27686_31_gram3068_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_31_gram3068_run32 := by decide +kernel

private theorem box27686_31_gram3068_run : box27686_31_gram3064_right.bind (run row27686Orientation.signs 33 0x61a5a62161a5a62161a5a621819361529840974021308493a273527380739143503140313270984084a743a787a3807376536372a371537132717051753170313270) = box27686_31_gram3068_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a62161a5a62161a5a621819361529840974021308493a273527380739143503140313270984084a743a787a3807376536372a371537132717051753170313270 box27686_31_gram3068_run0_eq (box27686_31_gram3068_run32_eq)

private def box27686_31_gram3068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3068_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram3068_left : Option (Grid 12) := box27686_31_gram3068_leftRows.map Grid.ofRows
private theorem box27686_31_gram3068_left_eq : splitChild? row27686Orientation.signs box27686_31_gram3068_run32 0 0 1 10 (136869301531349) false = box27686_31_gram3068_left := by decide +kernel

private def box27686_31_gram3068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram3068_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram3068_right : Option (Grid 12) := box27686_31_gram3068_rightRows.map Grid.ofRows
private theorem box27686_31_gram3068_right_eq : splitChild? row27686Orientation.signs box27686_31_gram3068_run32 0 0 1 10 (136869301531349) true = box27686_31_gram3068_right := by decide +kernel

private def box27686_31_gram3069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3068_left.bind (run row27686Orientation.signs 29 0x98b6984396718621762184a082a086b996b861a581939873807391439671a6218621762182a0984043a761a587a380a3a273a471a371a051a621))).map Grid.toRows)
private def box27686_31_gram3069_run0 : Option (Grid 12) := box27686_31_gram3069_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3069_run0_eq : (box27686_31_gram3068_left.bind (run row27686Orientation.signs 29 0x98b6984396718621762184a082a086b996b861a581939873807391439671a6218621762182a0984043a761a587a380a3a273a471a371a051a621)) = box27686_31_gram3069_run0 := by decide +kernel

private theorem box27686_31_gram3069_run : box27686_31_gram3068_left.bind (run row27686Orientation.signs 29 0x98b6984396718621762184a082a086b996b861a581939873807391439671a6218621762182a0984043a761a587a380a3a273a471a371a051a621) = box27686_31_gram3069_run0 :=
  box27686_31_gram3069_run0_eq

def box27686_31_gram3069 : Tree 12 := .close 29 0x98b6984396718621762184a082a086b996b861a581939873807391439671a6218621762182a0984043a761a587a380a3a273a471a371a051a621
private theorem box27686_31_gram3069_checked : box27686_31_gram3069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3068_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3069_run (by decide +kernel)

private def box27686_31_gram3070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram3068_right.bind (run row27686Orientation.signs 28 0x86b996b898b698439671862184a082a086b961a581938073984391439671a621762184a0984084a743a761a587a3a273a471a371a051a621))).map Grid.toRows)
private def box27686_31_gram3070_run0 : Option (Grid 12) := box27686_31_gram3070_run0Rows.map Grid.ofRows
private theorem box27686_31_gram3070_run0_eq : (box27686_31_gram3068_right.bind (run row27686Orientation.signs 28 0x86b996b898b698439671862184a082a086b961a581938073984391439671a621762184a0984084a743a761a587a3a273a471a371a051a621)) = box27686_31_gram3070_run0 := by decide +kernel

private theorem box27686_31_gram3070_run : box27686_31_gram3068_right.bind (run row27686Orientation.signs 28 0x86b996b898b698439671862184a082a086b961a581938073984391439671a621762184a0984084a743a761a587a3a273a471a371a051a621) = box27686_31_gram3070_run0 :=
  box27686_31_gram3070_run0_eq

def box27686_31_gram3070 : Tree 12 := .close 28 0x86b996b898b698439671862184a082a086b961a581938073984391439671a621762184a0984084a743a761a587a3a273a471a371a051a621
private theorem box27686_31_gram3070_checked : box27686_31_gram3070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3068_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram3070_run (by decide +kernel)

def box27686_31_gram3068 : Tree 12 := .split 33 0x61a5a62161a5a62161a5a621819361529840974021308493a273527380739143503140313270984084a743a787a3807376536372a371537132717051753170313270 1 10 (136869301531349) box27686_31_gram3069 box27686_31_gram3070
private theorem box27686_31_gram3068_checked : box27686_31_gram3068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3064_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3068_run box27686_31_gram3068_left_eq box27686_31_gram3068_right_eq box27686_31_gram3069_checked box27686_31_gram3070_checked

def box27686_31_gram3064 : Tree 12 := .split 6 0x70519741914375a1a4714371 3 7 (74960377582070) box27686_31_gram3065 box27686_31_gram3068
private theorem box27686_31_gram3064_checked : box27686_31_gram3064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3062_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3064_run box27686_31_gram3064_left_eq box27686_31_gram3064_right_eq box27686_31_gram3065_checked box27686_31_gram3068_checked

def box27686_31_gram3062 : Tree 12 := .split 3 0x5073705175a1 1 7 (-84797596348971) box27686_31_gram3063 box27686_31_gram3064
private theorem box27686_31_gram3062_checked : box27686_31_gram3062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3052_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3062_run box27686_31_gram3062_left_eq box27686_31_gram3062_right_eq box27686_31_gram3063_checked box27686_31_gram3064_checked

def box27686_31_gram3052 : Tree 12 := .split 0 0x0 1 10 (131267027983804) box27686_31_gram3053 box27686_31_gram3062
theorem box27686_31_gram3052_checked : box27686_31_gram3052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram3051_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram3052_run box27686_31_gram3052_left_eq box27686_31_gram3052_right_eq box27686_31_gram3053_checked box27686_31_gram3062_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
