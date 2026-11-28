module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram773_right.bind (run row27686Orientation.signs 9 0x632060525273503140313270537143717031))).map Grid.toRows)
private def box27686_29_gram787_run0 : Option (Grid 12) := box27686_29_gram787_run0Rows.map Grid.ofRows
private theorem box27686_29_gram787_run0_eq : (box27686_29_gram773_right.bind (run row27686Orientation.signs 9 0x632060525273503140313270537143717031)) = box27686_29_gram787_run0 := by decide +kernel

private theorem box27686_29_gram787_run : box27686_29_gram773_right.bind (run row27686Orientation.signs 9 0x632060525273503140313270537143717031) = box27686_29_gram787_run0 :=
  box27686_29_gram787_run0_eq

private def box27686_29_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram787_run0 0 0 1 10 (130234901195555) false).map Grid.toRows)
private def box27686_29_gram787_left : Option (Grid 12) := box27686_29_gram787_leftRows.map Grid.ofRows
private theorem box27686_29_gram787_left_eq : splitChild? row27686Orientation.signs box27686_29_gram787_run0 0 0 1 10 (130234901195555) false = box27686_29_gram787_left := by decide +kernel

private def box27686_29_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram787_run0 0 0 1 10 (130234901195555) true).map Grid.toRows)
private def box27686_29_gram787_right : Option (Grid 12) := box27686_29_gram787_rightRows.map Grid.ofRows
private theorem box27686_29_gram787_right_eq : splitChild? row27686Orientation.signs box27686_29_gram787_run0 0 0 1 10 (130234901195555) true = box27686_29_gram787_right := by decide +kernel

private def box27686_29_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram787_left.bind (run row27686Orientation.signs 9 0x985384a787a3954387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram788_run0 : Option (Grid 12) := box27686_29_gram788_run0Rows.map Grid.ofRows
private theorem box27686_29_gram788_run0_eq : (box27686_29_gram787_left.bind (run row27686Orientation.signs 9 0x985384a787a3954387a175a154a1a471a371)) = box27686_29_gram788_run0 := by decide +kernel

private theorem box27686_29_gram788_run : box27686_29_gram787_left.bind (run row27686Orientation.signs 9 0x985384a787a3954387a175a154a1a471a371) = box27686_29_gram788_run0 :=
  box27686_29_gram788_run0_eq

private def box27686_29_gram788_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram788_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram788_left : Option (Grid 12) := box27686_29_gram788_leftRows.map Grid.ofRows
private theorem box27686_29_gram788_left_eq : splitChild? row27686Orientation.signs box27686_29_gram788_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram788_left := by decide +kernel

private def box27686_29_gram788_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram788_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram788_right : Option (Grid 12) := box27686_29_gram788_rightRows.map Grid.ofRows
private theorem box27686_29_gram788_right_eq : splitChild? row27686Orientation.signs box27686_29_gram788_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram788_right := by decide +kernel

private def box27686_29_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram788_left.bind (run row27686Orientation.signs 32 0x61a5a6755273a6537653763232102173635232105273217398403210849321739840321090a384932173984032108493a98321733210217332102173a9409840321090a3a983217380738471537140313270a940984087a375a38493a07380739143a37143717031))).map Grid.toRows)
private def box27686_29_gram789_run0 : Option (Grid 12) := box27686_29_gram789_run0Rows.map Grid.ofRows
private theorem box27686_29_gram789_run0_eq : (box27686_29_gram788_left.bind (run row27686Orientation.signs 32 0x61a5a6755273a6537653763232102173635232105273217398403210849321739840321090a384932173984032108493a98321733210217332102173a9409840321090a3a983217380738471537140313270a940984087a375a38493a07380739143a37143717031)) = box27686_29_gram789_run0 := by decide +kernel

private def box27686_29_gram789_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram789_run0.bind (run row27686Orientation.signs 20 0x61a5a6755273a6537653763232102173635232105273217398403210849321739840321090a38493))).map Grid.toRows)
private def box27686_29_gram789_run32 : Option (Grid 12) := box27686_29_gram789_run32Rows.map Grid.ofRows
private theorem box27686_29_gram789_run32_eq : (box27686_29_gram789_run0.bind (run row27686Orientation.signs 20 0x61a5a6755273a6537653763232102173635232105273217398403210849321739840321090a38493)) = box27686_29_gram789_run32 := by decide +kernel

private theorem box27686_29_gram789_run : box27686_29_gram788_left.bind (run row27686Orientation.signs 52 0x61a5a6755273a6537653763232102173635232105273217398403210849321739840321090a384932173984032108493a98321733210217332102173a9409840321090a3a983217380738471537140313270a940984087a375a38493a07380739143a37143717031) = box27686_29_gram789_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x61a5a6755273a6537653763232102173635232105273217398403210849321739840321090a384932173984032108493a98321733210217332102173a9409840321090a3a983217380738471537140313270a940984087a375a38493a07380739143a37143717031 box27686_29_gram789_run0_eq (box27686_29_gram789_run32_eq)

private def box27686_29_gram789_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram789_run32 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram789_left : Option (Grid 12) := box27686_29_gram789_leftRows.map Grid.ofRows
private theorem box27686_29_gram789_left_eq : splitChild? row27686Orientation.signs box27686_29_gram789_run32 0 0 1 7 (-79952770717216) false = box27686_29_gram789_left := by decide +kernel

private def box27686_29_gram789_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram789_run32 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram789_right : Option (Grid 12) := box27686_29_gram789_rightRows.map Grid.ofRows
private theorem box27686_29_gram789_right_eq : splitChild? row27686Orientation.signs box27686_29_gram789_run32 0 0 1 7 (-79952770717216) true = box27686_29_gram789_right := by decide +kernel

private def box27686_29_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram789_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a94087a380a38273527381732173a073914375a19671a471a3715371437197317031))).map Grid.toRows)
private def box27686_29_gram790_run0 : Option (Grid 12) := box27686_29_gram790_run0Rows.map Grid.ofRows
private theorem box27686_29_gram790_run0_eq : (box27686_29_gram789_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a94087a380a38273527381732173a073914375a19671a471a3715371437197317031)) = box27686_29_gram790_run0 := by decide +kernel

private def box27686_29_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram790_run0.bind (run row27686Orientation.signs 5 0x8162826186b996b861a5))).map Grid.toRows)
private def box27686_29_gram790_run32 : Option (Grid 12) := box27686_29_gram790_run32Rows.map Grid.ofRows
private theorem box27686_29_gram790_run32_eq : (box27686_29_gram790_run0.bind (run row27686Orientation.signs 5 0x8162826186b996b861a5)) = box27686_29_gram790_run32 := by decide +kernel

private theorem box27686_29_gram790_run : box27686_29_gram789_left.bind (run row27686Orientation.signs 37 0x8162826186b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a94087a380a38273527381732173a073914375a19671a471a3715371437197317031) = box27686_29_gram790_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x8162826186b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a94087a380a38273527381732173a073914375a19671a471a3715371437197317031 box27686_29_gram790_run0_eq (box27686_29_gram790_run32_eq)

def box27686_29_gram790 : Tree 12 := .close 37 0x8162826186b996b861a596a382a3a9839873a27381732173a6536352637153719731862182703270a94087a380a38273527381732173a073914375a19671a471a3715371437197317031
private theorem box27686_29_gram790_checked : box27686_29_gram790.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram789_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram790_run (by decide +kernel)

private def box27686_29_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram789_right.bind (run row27686Orientation.signs 32 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a1547153719731403186218270a940321086b961a5a67587a396a375a380a3a983a2738273527381732173a0738073a6539143635287a175a19671a471a37163715371437197317031))).map Grid.toRows)
private def box27686_29_gram791_run0 : Option (Grid 12) := box27686_29_gram791_run0Rows.map Grid.ofRows
private theorem box27686_29_gram791_run0_eq : (box27686_29_gram789_right.bind (run row27686Orientation.signs 32 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a1547153719731403186218270a940321086b961a5a67587a396a375a380a3a983a2738273527381732173a0738073a6539143635287a175a19671a471a37163715371437197317031)) = box27686_29_gram791_run0 := by decide +kernel

private def box27686_29_gram791_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram791_run0.bind (run row27686Orientation.signs 32 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a15471537197314031))).map Grid.toRows)
private def box27686_29_gram791_run32 : Option (Grid 12) := box27686_29_gram791_run32Rows.map Grid.ofRows
private theorem box27686_29_gram791_run32_eq : (box27686_29_gram791_run0.bind (run row27686Orientation.signs 32 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a15471537197314031)) = box27686_29_gram791_run32 := by decide +kernel

private def box27686_29_gram791_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram791_run32.bind (run row27686Orientation.signs 1 0x5296))).map Grid.toRows)
private def box27686_29_gram791_run64 : Option (Grid 12) := box27686_29_gram791_run64Rows.map Grid.ofRows
private theorem box27686_29_gram791_run64_eq : (box27686_29_gram791_run32.bind (run row27686Orientation.signs 1 0x5296)) = box27686_29_gram791_run64 := by decide +kernel

private theorem box27686_29_gram791_run : box27686_29_gram789_right.bind (run row27686Orientation.signs 65 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a1547153719731403186218270a940321086b961a5a67587a396a375a380a3a983a2738273527381732173a0738073a6539143635287a175a19671a471a37163715371437197317031) = box27686_29_gram791_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a1547153719731403186218270a940321086b961a5a67587a396a375a380a3a983a2738273527381732173a0738073a6539143635287a175a19671a471a37163715371437197317031 box27686_29_gram791_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a15471537197314031 box27686_29_gram791_run32_eq (box27686_29_gram791_run64_eq))

def box27686_29_gram791 : Tree 12 := .close 65 0x529692a396839873a2735273635263718621a9409740321086b996b861a596a382a3a9839873a2738273527381732173a65395436352763282a1547153719731403186218270a940321086b961a5a67587a396a375a380a3a983a2738273527381732173a0738073a6539143635287a175a19671a471a37163715371437197317031
private theorem box27686_29_gram791_checked : box27686_29_gram791.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram789_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram791_run (by decide +kernel)

def box27686_29_gram789 : Tree 12 := .split 52 0x61a5a6755273a6537653763232102173635232105273217398403210849321739840321090a384932173984032108493a98321733210217332102173a9409840321090a3a983217380738471537140313270a940984087a375a38493a07380739143a37143717031 1 7 (-79952770717216) box27686_29_gram790 box27686_29_gram791
private theorem box27686_29_gram789_checked : box27686_29_gram789.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram788_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram789_run box27686_29_gram789_left_eq box27686_29_gram789_right_eq box27686_29_gram790_checked box27686_29_gram791_checked

private def box27686_29_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram788_right.bind (run row27686Orientation.signs 32 0x61a5a67552732173a653765363527632321052732173321021736352321052732173984032108493217387a184715031a9409840321090a3817321738073537140313270a94087a375a3a0739143a37143717031))).map Grid.toRows)
private def box27686_29_gram792_run0 : Option (Grid 12) := box27686_29_gram792_run0Rows.map Grid.ofRows
private theorem box27686_29_gram792_run0_eq : (box27686_29_gram788_right.bind (run row27686Orientation.signs 32 0x61a5a67552732173a653765363527632321052732173321021736352321052732173984032108493217387a184715031a9409840321090a3817321738073537140313270a94087a375a3a0739143a37143717031)) = box27686_29_gram792_run0 := by decide +kernel

private def box27686_29_gram792_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram792_run0.bind (run row27686Orientation.signs 10 0x61a5a67552732173a65376536352763232105273))).map Grid.toRows)
private def box27686_29_gram792_run32 : Option (Grid 12) := box27686_29_gram792_run32Rows.map Grid.ofRows
private theorem box27686_29_gram792_run32_eq : (box27686_29_gram792_run0.bind (run row27686Orientation.signs 10 0x61a5a67552732173a65376536352763232105273)) = box27686_29_gram792_run32 := by decide +kernel

private theorem box27686_29_gram792_run : box27686_29_gram788_right.bind (run row27686Orientation.signs 42 0x61a5a67552732173a653765363527632321052732173321021736352321052732173984032108493217387a184715031a9409840321090a3817321738073537140313270a94087a375a3a0739143a37143717031) = box27686_29_gram792_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61a5a67552732173a653765363527632321052732173321021736352321052732173984032108493217387a184715031a9409840321090a3817321738073537140313270a94087a375a3a0739143a37143717031 box27686_29_gram792_run0_eq (box27686_29_gram792_run32_eq)

private def box27686_29_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram792_run32 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram792_left : Option (Grid 12) := box27686_29_gram792_leftRows.map Grid.ofRows
private theorem box27686_29_gram792_left_eq : splitChild? row27686Orientation.signs box27686_29_gram792_run32 0 0 1 7 (-79952770717216) false = box27686_29_gram792_left := by decide +kernel

private def box27686_29_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram792_run32 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram792_right : Option (Grid 12) := box27686_29_gram792_rightRows.map Grid.ofRows
private theorem box27686_29_gram792_right_eq : splitChild? row27686Orientation.signs box27686_29_gram792_run32 0 0 1 7 (-79952770717216) true = box27686_29_gram792_right := by decide +kernel

private def box27686_29_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram792_left.bind (run row27686Orientation.signs 32 0x98b698a39873967376926352763296716371537197318621762192a03270a94086b961a597a387a396a392a382a390a3a9839873a2738273527381732173a073a653765391436352763275a19671a471a371637153714371973170313210))).map Grid.toRows)
private def box27686_29_gram793_run0 : Option (Grid 12) := box27686_29_gram793_run0Rows.map Grid.ofRows
private theorem box27686_29_gram793_run0_eq : (box27686_29_gram792_left.bind (run row27686Orientation.signs 32 0x98b698a39873967376926352763296716371537197318621762192a03270a94086b961a597a387a396a392a382a390a3a9839873a2738273527381732173a073a653765391436352763275a19671a471a371637153714371973170313210)) = box27686_29_gram793_run0 := by decide +kernel

private def box27686_29_gram793_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram793_run0.bind (run row27686Orientation.signs 15 0x98b698a39873967376926352763296716371537197318621762192a03270))).map Grid.toRows)
private def box27686_29_gram793_run32 : Option (Grid 12) := box27686_29_gram793_run32Rows.map Grid.ofRows
private theorem box27686_29_gram793_run32_eq : (box27686_29_gram793_run0.bind (run row27686Orientation.signs 15 0x98b698a39873967376926352763296716371537197318621762192a03270)) = box27686_29_gram793_run32 := by decide +kernel

private theorem box27686_29_gram793_run : box27686_29_gram792_left.bind (run row27686Orientation.signs 47 0x98b698a39873967376926352763296716371537197318621762192a03270a94086b961a597a387a396a392a382a390a3a9839873a2738273527381732173a073a653765391436352763275a19671a471a371637153714371973170313210) = box27686_29_gram793_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b698a39873967376926352763296716371537197318621762192a03270a94086b961a597a387a396a392a382a390a3a9839873a2738273527381732173a073a653765391436352763275a19671a471a371637153714371973170313210 box27686_29_gram793_run0_eq (box27686_29_gram793_run32_eq)

def box27686_29_gram793 : Tree 12 := .close 47 0x98b698a39873967376926352763296716371537197318621762192a03270a94086b961a597a387a396a392a382a390a3a9839873a2738273527381732173a073a653765391436352763275a19671a471a371637153714371973170313210
private theorem box27686_29_gram793_checked : box27686_29_gram793.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram792_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram793_run (by decide +kernel)

private def box27686_29_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram792_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873635276329731862132709650a94086b961a5957497a387a396a375a382a390a3a983a2738273527381732173a0735073a6539543914360726352605287a175a19671a4715471a37163715371437197317031))).map Grid.toRows)
private def box27686_29_gram794_run0 : Option (Grid 12) := box27686_29_gram794_run0Rows.map Grid.ofRows
private theorem box27686_29_gram794_run0_eq : (box27686_29_gram792_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a6759873635276329731862132709650a94086b961a5957497a387a396a375a382a390a3a983a2738273527381732173a0735073a6539543914360726352605287a175a19671a4715471a37163715371437197317031)) = box27686_29_gram794_run0 := by decide +kernel

private def box27686_29_gram794_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram794_run0.bind (run row27686Orientation.signs 14 0x63a996b898b6a6759873635276329731862132709650a94086b961a5))).map Grid.toRows)
private def box27686_29_gram794_run32 : Option (Grid 12) := box27686_29_gram794_run32Rows.map Grid.ofRows
private theorem box27686_29_gram794_run32_eq : (box27686_29_gram794_run0.bind (run row27686Orientation.signs 14 0x63a996b898b6a6759873635276329731862132709650a94086b961a5)) = box27686_29_gram794_run32 := by decide +kernel

private theorem box27686_29_gram794_run : box27686_29_gram792_right.bind (run row27686Orientation.signs 46 0x63a996b898b6a6759873635276329731862132709650a94086b961a5957497a387a396a375a382a390a3a983a2738273527381732173a0735073a6539543914360726352605287a175a19671a4715471a37163715371437197317031) = box27686_29_gram794_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63a996b898b6a6759873635276329731862132709650a94086b961a5957497a387a396a375a382a390a3a983a2738273527381732173a0735073a6539543914360726352605287a175a19671a4715471a37163715371437197317031 box27686_29_gram794_run0_eq (box27686_29_gram794_run32_eq)

def box27686_29_gram794 : Tree 12 := .close 46 0x63a996b898b6a6759873635276329731862132709650a94086b961a5957497a387a396a375a382a390a3a983a2738273527381732173a0735073a6539543914360726352605287a175a19671a4715471a37163715371437197317031
private theorem box27686_29_gram794_checked : box27686_29_gram794.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram792_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram794_run (by decide +kernel)

def box27686_29_gram792 : Tree 12 := .split 42 0x61a5a67552732173a653765363527632321052732173321021736352321052732173984032108493217387a184715031a9409840321090a3817321738073537140313270a94087a375a3a0739143a37143717031 1 7 (-79952770717216) box27686_29_gram793 box27686_29_gram794
private theorem box27686_29_gram792_checked : box27686_29_gram792.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram788_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram792_run box27686_29_gram792_left_eq box27686_29_gram792_right_eq box27686_29_gram793_checked box27686_29_gram794_checked

def box27686_29_gram788 : Tree 12 := .split 9 0x985384a787a3954387a175a154a1a471a371 3 7 (-7985284099849) box27686_29_gram789 box27686_29_gram792
private theorem box27686_29_gram788_checked : box27686_29_gram788.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram787_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram788_run box27686_29_gram788_left_eq box27686_29_gram788_right_eq box27686_29_gram789_checked box27686_29_gram792_checked

private def box27686_29_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram787_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram795_run0 : Option (Grid 12) := box27686_29_gram795_run0Rows.map Grid.ofRows
private theorem box27686_29_gram795_run0_eq : (box27686_29_gram787_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram795_run0 := by decide +kernel

private theorem box27686_29_gram795_run : box27686_29_gram787_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram795_run0 :=
  box27686_29_gram795_run0_eq

private def box27686_29_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram795_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram795_left : Option (Grid 12) := box27686_29_gram795_leftRows.map Grid.ofRows
private theorem box27686_29_gram795_left_eq : splitChild? row27686Orientation.signs box27686_29_gram795_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram795_left := by decide +kernel

private def box27686_29_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram795_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram795_right : Option (Grid 12) := box27686_29_gram795_rightRows.map Grid.ofRows
private theorem box27686_29_gram795_right_eq : splitChild? row27686Orientation.signs box27686_29_gram795_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram795_right := by decide +kernel

private def box27686_29_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram795_left.bind (run row27686Orientation.signs 12 0x52738173217387a1327087a375a38493a371537143717031))).map Grid.toRows)
private def box27686_29_gram796_run0 : Option (Grid 12) := box27686_29_gram796_run0Rows.map Grid.ofRows
private theorem box27686_29_gram796_run0_eq : (box27686_29_gram795_left.bind (run row27686Orientation.signs 12 0x52738173217387a1327087a375a38493a371537143717031)) = box27686_29_gram796_run0 := by decide +kernel

private theorem box27686_29_gram796_run : box27686_29_gram795_left.bind (run row27686Orientation.signs 12 0x52738173217387a1327087a375a38493a371537143717031) = box27686_29_gram796_run0 :=
  box27686_29_gram796_run0_eq

private def box27686_29_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram796_run0 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram796_left : Option (Grid 12) := box27686_29_gram796_leftRows.map Grid.ofRows
private theorem box27686_29_gram796_left_eq : splitChild? row27686Orientation.signs box27686_29_gram796_run0 0 0 1 7 (-79952770717216) false = box27686_29_gram796_left := by decide +kernel

private def box27686_29_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram796_run0 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram796_right : Option (Grid 12) := box27686_29_gram796_rightRows.map Grid.ofRows
private theorem box27686_29_gram796_right_eq : splitChild? row27686Orientation.signs box27686_29_gram796_run0 0 0 1 7 (-79952770717216) true = box27686_29_gram796_right := by decide +kernel

private def box27686_29_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram796_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396736352763286217621a940974086b961a596a390a398738273527381732173a653765363529741973140313270a9409840961061a5a67587a375a35273a0738073a65391436352605275a1a4718471a37163715371437170313210))).map Grid.toRows)
private def box27686_29_gram797_run0 : Option (Grid 12) := box27686_29_gram797_run0Rows.map Grid.ofRows
private theorem box27686_29_gram797_run0_eq : (box27686_29_gram796_left.bind (run row27686Orientation.signs 32 0x63a996b898b6a675987396736352763286217621a940974086b961a596a390a398738273527381732173a653765363529741973140313270a9409840961061a5a67587a375a35273a0738073a65391436352605275a1a4718471a37163715371437170313210)) = box27686_29_gram797_run0 := by decide +kernel

private def box27686_29_gram797_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram797_run0.bind (run row27686Orientation.signs 19 0x63a996b898b6a675987396736352763286217621a940974086b961a596a390a3987382735273))).map Grid.toRows)
private def box27686_29_gram797_run32 : Option (Grid 12) := box27686_29_gram797_run32Rows.map Grid.ofRows
private theorem box27686_29_gram797_run32_eq : (box27686_29_gram797_run0.bind (run row27686Orientation.signs 19 0x63a996b898b6a675987396736352763286217621a940974086b961a596a390a3987382735273)) = box27686_29_gram797_run32 := by decide +kernel

private theorem box27686_29_gram797_run : box27686_29_gram796_left.bind (run row27686Orientation.signs 51 0x63a996b898b6a675987396736352763286217621a940974086b961a596a390a398738273527381732173a653765363529741973140313270a9409840961061a5a67587a375a35273a0738073a65391436352605275a1a4718471a37163715371437170313210) = box27686_29_gram797_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63a996b898b6a675987396736352763286217621a940974086b961a596a390a398738273527381732173a653765363529741973140313270a9409840961061a5a67587a375a35273a0738073a65391436352605275a1a4718471a37163715371437170313210 box27686_29_gram797_run0_eq (box27686_29_gram797_run32_eq)

def box27686_29_gram797 : Tree 12 := .close 51 0x63a996b898b6a675987396736352763286217621a940974086b961a596a390a398738273527381732173a653765363529741973140313270a9409840961061a5a67587a375a35273a0738073a65391436352605275a1a4718471a37163715371437170313210
private theorem box27686_29_gram797_checked : box27686_29_gram797.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram796_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram797_run (by decide +kernel)

private def box27686_29_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram796_right.bind (run row27686Orientation.signs 32 0x529692a3a2735273a953956296523210957496a392a3a27352732173954396715471974132a0a94061a5a67575a3a273a073a653765391436352a471a37163715371437170313210))).map Grid.toRows)
private def box27686_29_gram798_run0 : Option (Grid 12) := box27686_29_gram798_run0Rows.map Grid.ofRows
private theorem box27686_29_gram798_run0_eq : (box27686_29_gram796_right.bind (run row27686Orientation.signs 32 0x529692a3a2735273a953956296523210957496a392a3a27352732173954396715471974132a0a94061a5a67575a3a273a073a653765391436352a471a37163715371437170313210)) = box27686_29_gram798_run0 := by decide +kernel

private def box27686_29_gram798_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram798_run0.bind (run row27686Orientation.signs 4 0x529692a3a2735273))).map Grid.toRows)
private def box27686_29_gram798_run32 : Option (Grid 12) := box27686_29_gram798_run32Rows.map Grid.ofRows
private theorem box27686_29_gram798_run32_eq : (box27686_29_gram798_run0.bind (run row27686Orientation.signs 4 0x529692a3a2735273)) = box27686_29_gram798_run32 := by decide +kernel

private theorem box27686_29_gram798_run : box27686_29_gram796_right.bind (run row27686Orientation.signs 36 0x529692a3a2735273a953956296523210957496a392a3a27352732173954396715471974132a0a94061a5a67575a3a273a073a653765391436352a471a37163715371437170313210) = box27686_29_gram798_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x529692a3a2735273a953956296523210957496a392a3a27352732173954396715471974132a0a94061a5a67575a3a273a073a653765391436352a471a37163715371437170313210 box27686_29_gram798_run0_eq (box27686_29_gram798_run32_eq)

def box27686_29_gram798 : Tree 12 := .close 36 0x529692a3a2735273a953956296523210957496a392a3a27352732173954396715471974132a0a94061a5a67575a3a273a073a653765391436352a471a37163715371437170313210
private theorem box27686_29_gram798_checked : box27686_29_gram798.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram796_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram798_run (by decide +kernel)

def box27686_29_gram796 : Tree 12 := .split 12 0x52738173217387a1327087a375a38493a371537143717031 1 7 (-79952770717216) box27686_29_gram797 box27686_29_gram798
private theorem box27686_29_gram796_checked : box27686_29_gram796.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram795_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram796_run box27686_29_gram796_left_eq box27686_29_gram796_right_eq box27686_29_gram797_checked box27686_29_gram798_checked

private def box27686_29_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram795_right.bind (run row27686Orientation.signs 32 0x849352732173763298403210849321736352984032108493984084932173984032108493217387a18471984032108493527381732173807387a184714031327087a3a37143717031))).map Grid.toRows)
private def box27686_29_gram799_run0 : Option (Grid 12) := box27686_29_gram799_run0Rows.map Grid.ofRows
private theorem box27686_29_gram799_run0_eq : (box27686_29_gram795_right.bind (run row27686Orientation.signs 32 0x849352732173763298403210849321736352984032108493984084932173984032108493217387a18471984032108493527381732173807387a184714031327087a3a37143717031)) = box27686_29_gram799_run0 := by decide +kernel

private def box27686_29_gram799_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram799_run0.bind (run row27686Orientation.signs 4 0x8493527321737632))).map Grid.toRows)
private def box27686_29_gram799_run32 : Option (Grid 12) := box27686_29_gram799_run32Rows.map Grid.ofRows
private theorem box27686_29_gram799_run32_eq : (box27686_29_gram799_run0.bind (run row27686Orientation.signs 4 0x8493527321737632)) = box27686_29_gram799_run32 := by decide +kernel

private theorem box27686_29_gram799_run : box27686_29_gram795_right.bind (run row27686Orientation.signs 36 0x849352732173763298403210849321736352984032108493984084932173984032108493217387a18471984032108493527381732173807387a184714031327087a3a37143717031) = box27686_29_gram799_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x849352732173763298403210849321736352984032108493984084932173984032108493217387a18471984032108493527381732173807387a184714031327087a3a37143717031 box27686_29_gram799_run0_eq (box27686_29_gram799_run32_eq)

private def box27686_29_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram799_run32 0 0 1 7 (-79952770717216) false).map Grid.toRows)
private def box27686_29_gram799_left : Option (Grid 12) := box27686_29_gram799_leftRows.map Grid.ofRows
private theorem box27686_29_gram799_left_eq : splitChild? row27686Orientation.signs box27686_29_gram799_run32 0 0 1 7 (-79952770717216) false = box27686_29_gram799_left := by decide +kernel

private def box27686_29_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram799_run32 0 0 1 7 (-79952770717216) true).map Grid.toRows)
private def box27686_29_gram799_right : Option (Grid 12) := box27686_29_gram799_rightRows.map Grid.ofRows
private theorem box27686_29_gram799_right_eq : splitChild? row27686Orientation.signs box27686_29_gram799_run32 0 0 1 7 (-79952770717216) true = box27686_29_gram799_right := by decide +kernel

private def box27686_29_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram799_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673635276326371537186217621974086b961a575a390a3987396738273527381732173a6536352763296719731403176213270a940984061a587a352732173a0738073a65376539143635275a1a4718471a37163715371437170313210))).map Grid.toRows)
private def box27686_29_gram800_run0 : Option (Grid 12) := box27686_29_gram800_run0Rows.map Grid.ofRows
private theorem box27686_29_gram800_run0_eq : (box27686_29_gram799_left.bind (run row27686Orientation.signs 32 0x63b8b39898b698739673635276326371537186217621974086b961a575a390a3987396738273527381732173a6536352763296719731403176213270a940984061a587a352732173a0738073a65376539143635275a1a4718471a37163715371437170313210)) = box27686_29_gram800_run0 := by decide +kernel

private def box27686_29_gram800_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram800_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b698739673635276326371537186217621974086b961a575a390a3987396738273))).map Grid.toRows)
private def box27686_29_gram800_run32 : Option (Grid 12) := box27686_29_gram800_run32Rows.map Grid.ofRows
private theorem box27686_29_gram800_run32_eq : (box27686_29_gram800_run0.bind (run row27686Orientation.signs 19 0x63b8b39898b698739673635276326371537186217621974086b961a575a390a3987396738273)) = box27686_29_gram800_run32 := by decide +kernel

private theorem box27686_29_gram800_run : box27686_29_gram799_left.bind (run row27686Orientation.signs 51 0x63b8b39898b698739673635276326371537186217621974086b961a575a390a3987396738273527381732173a6536352763296719731403176213270a940984061a587a352732173a0738073a65376539143635275a1a4718471a37163715371437170313210) = box27686_29_gram800_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63b8b39898b698739673635276326371537186217621974086b961a575a390a3987396738273527381732173a6536352763296719731403176213270a940984061a587a352732173a0738073a65376539143635275a1a4718471a37163715371437170313210 box27686_29_gram800_run0_eq (box27686_29_gram800_run32_eq)

def box27686_29_gram800 : Tree 12 := .close 51 0x63b8b39898b698739673635276326371537186217621974086b961a575a390a3987396738273527381732173a6536352763296719731403176213270a940984061a587a352732173a0738073a65376539143635275a1a4718471a37163715371437170313210
private theorem box27686_29_gram800_checked : box27686_29_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram799_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram800_run (by decide +kernel)

private def box27686_29_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram799_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a39652635276328621a940321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a19671547163715371974197313270a940984061a5a67587a375a352738173a0738073a65376539143a4718471a3715371437170313210))).map Grid.toRows)
private def box27686_29_gram801_run0 : Option (Grid 12) := box27686_29_gram801_run0Rows.map Grid.ofRows
private theorem box27686_29_gram801_run0_eq : (box27686_29_gram799_right.bind (run row27686Orientation.signs 32 0x63a996b898b6a67575a39652635276328621a940321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a19671547163715371974197313270a940984061a5a67587a375a352738173a0738073a65376539143a4718471a3715371437170313210)) = box27686_29_gram801_run0 := by decide +kernel

private def box27686_29_gram801_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram801_run0.bind (run row27686Orientation.signs 22 0x63a996b898b6a67575a39652635276328621a940321086b961a5957496a392a390a39873a273827352738173))).map Grid.toRows)
private def box27686_29_gram801_run32 : Option (Grid 12) := box27686_29_gram801_run32Rows.map Grid.ofRows
private theorem box27686_29_gram801_run32_eq : (box27686_29_gram801_run0.bind (run row27686Orientation.signs 22 0x63a996b898b6a67575a39652635276328621a940321086b961a5957496a392a390a39873a273827352738173)) = box27686_29_gram801_run32 := by decide +kernel

private theorem box27686_29_gram801_run : box27686_29_gram799_right.bind (run row27686Orientation.signs 54 0x63a996b898b6a67575a39652635276328621a940321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a19671547163715371974197313270a940984061a5a67587a375a352738173a0738073a65376539143a4718471a3715371437170313210) = box27686_29_gram801_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x63a996b898b6a67575a39652635276328621a940321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a19671547163715371974197313270a940984061a5a67587a375a352738173a0738073a65376539143a4718471a3715371437170313210 box27686_29_gram801_run0_eq (box27686_29_gram801_run32_eq)

def box27686_29_gram801 : Tree 12 := .close 54 0x63a996b898b6a67575a39652635276328621a940321086b961a5957496a392a390a39873a2738273527381732173a6539543635287a19671547163715371974197313270a940984061a5a67587a375a352738173a0738073a65376539143a4718471a3715371437170313210
private theorem box27686_29_gram801_checked : box27686_29_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram799_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram801_run (by decide +kernel)

def box27686_29_gram799 : Tree 12 := .split 36 0x849352732173763298403210849321736352984032108493984084932173984032108493217387a18471984032108493527381732173807387a184714031327087a3a37143717031 1 7 (-79952770717216) box27686_29_gram800 box27686_29_gram801
private theorem box27686_29_gram799_checked : box27686_29_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram795_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram799_run box27686_29_gram799_left_eq box27686_29_gram799_right_eq box27686_29_gram800_checked box27686_29_gram801_checked

def box27686_29_gram795 : Tree 12 := .split 1 0x75a1 3 7 (-7985284099849) box27686_29_gram796 box27686_29_gram799
private theorem box27686_29_gram795_checked : box27686_29_gram795.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram787_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram795_run box27686_29_gram795_left_eq box27686_29_gram795_right_eq box27686_29_gram796_checked box27686_29_gram799_checked

def box27686_29_gram787 : Tree 12 := .split 9 0x632060525273503140313270537143717031 1 10 (130234901195555) box27686_29_gram788 box27686_29_gram795
theorem box27686_29_gram787_checked : box27686_29_gram787.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram773_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram787_run box27686_29_gram787_left_eq box27686_29_gram787_right_eq box27686_29_gram788_checked box27686_29_gram795_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
