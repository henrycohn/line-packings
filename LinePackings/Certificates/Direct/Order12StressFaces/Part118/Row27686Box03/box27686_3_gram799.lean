module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box03.Bounds

/-! # Gram checks for row 27686 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_3_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram798_left.bind (run row27686Orientation.signs 3 0x954154717031))).map Grid.toRows)
private def box27686_3_gram799_run0 : Option (Grid 12) := box27686_3_gram799_run0Rows.map Grid.ofRows
private theorem box27686_3_gram799_run0_eq : (box27686_3_gram798_left.bind (run row27686Orientation.signs 3 0x954154717031)) = box27686_3_gram799_run0 := by decide +kernel

private theorem box27686_3_gram799_run : box27686_3_gram798_left.bind (run row27686Orientation.signs 3 0x954154717031) = box27686_3_gram799_run0 :=
  box27686_3_gram799_run0_eq

private def box27686_3_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram799_run0 0 0 1 10 (133535555458154) false).map Grid.toRows)
private def box27686_3_gram799_left : Option (Grid 12) := box27686_3_gram799_leftRows.map Grid.ofRows
private theorem box27686_3_gram799_left_eq : splitChild? row27686Orientation.signs box27686_3_gram799_run0 0 0 1 10 (133535555458154) false = box27686_3_gram799_left := by decide +kernel

private def box27686_3_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram799_run0 0 0 1 10 (133535555458154) true).map Grid.toRows)
private def box27686_3_gram799_right : Option (Grid 12) := box27686_3_gram799_rightRows.map Grid.ofRows
private theorem box27686_3_gram799_right_eq : splitChild? row27686Orientation.signs box27686_3_gram799_run0 0 0 1 10 (133535555458154) true = box27686_3_gram799_right := by decide +kernel

private def box27686_3_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram799_left.bind (run row27686Orientation.signs 7 0xa05143a7507375a1a471a371a941))).map Grid.toRows)
private def box27686_3_gram800_run0 : Option (Grid 12) := box27686_3_gram800_run0Rows.map Grid.ofRows
private theorem box27686_3_gram800_run0_eq : (box27686_3_gram799_left.bind (run row27686Orientation.signs 7 0xa05143a7507375a1a471a371a941)) = box27686_3_gram800_run0 := by decide +kernel

private theorem box27686_3_gram800_run : box27686_3_gram799_left.bind (run row27686Orientation.signs 7 0xa05143a7507375a1a471a371a941) = box27686_3_gram800_run0 :=
  box27686_3_gram800_run0_eq

private def box27686_3_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram800_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram800_left : Option (Grid 12) := box27686_3_gram800_leftRows.map Grid.ofRows
private theorem box27686_3_gram800_left_eq : splitChild? row27686Orientation.signs box27686_3_gram800_run0 0 0 3 7 (95474591658269) false = box27686_3_gram800_left := by decide +kernel

private def box27686_3_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram800_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram800_right : Option (Grid 12) := box27686_3_gram800_rightRows.map Grid.ofRows
private theorem box27686_3_gram800_right_eq : splitChild? row27686Orientation.signs box27686_3_gram800_run0 0 0 3 7 (95474591658269) true = box27686_3_gram800_right := by decide +kernel

private def box27686_3_gram801_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram800_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_3_gram801_run0 : Option (Grid 12) := box27686_3_gram801_run0Rows.map Grid.ofRows
private theorem box27686_3_gram801_run0_eq : (box27686_3_gram800_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_3_gram801_run0 := by decide +kernel

private theorem box27686_3_gram801_run : box27686_3_gram800_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_3_gram801_run0 :=
  box27686_3_gram801_run0_eq

private def box27686_3_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram801_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram801_left : Option (Grid 12) := box27686_3_gram801_leftRows.map Grid.ofRows
private theorem box27686_3_gram801_left_eq : splitChild? row27686Orientation.signs box27686_3_gram801_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram801_left := by decide +kernel

private def box27686_3_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram801_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram801_right : Option (Grid 12) := box27686_3_gram801_rightRows.map Grid.ofRows
private theorem box27686_3_gram801_right_eq : splitChild? row27686Orientation.signs box27686_3_gram801_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram801_right := by decide +kernel

private def box27686_3_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram801_left.bind (run row27686Orientation.signs 32 0x4310409884a743a7a487a387807387a1874190318490984084a79174819397839173807387a18741903184a08490a48098409174819397838073984387a184938193403198a084a0a940983087a380a38473a0739143a072a471a37143717031))).map Grid.toRows)
private def box27686_3_gram802_run0 : Option (Grid 12) := box27686_3_gram802_run0Rows.map Grid.ofRows
private theorem box27686_3_gram802_run0_eq : (box27686_3_gram801_left.bind (run row27686Orientation.signs 32 0x4310409884a743a7a487a387807387a1874190318490984084a79174819397839173807387a18741903184a08490a48098409174819397838073984387a184938193403198a084a0a940983087a380a38473a0739143a072a471a37143717031)) = box27686_3_gram802_run0 := by decide +kernel

private def box27686_3_gram802_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram802_run0.bind (run row27686Orientation.signs 16 0x4310409884a743a7a487a387807387a1874190318490984084a7917481939783))).map Grid.toRows)
private def box27686_3_gram802_run32 : Option (Grid 12) := box27686_3_gram802_run32Rows.map Grid.ofRows
private theorem box27686_3_gram802_run32_eq : (box27686_3_gram802_run0.bind (run row27686Orientation.signs 16 0x4310409884a743a7a487a387807387a1874190318490984084a7917481939783)) = box27686_3_gram802_run32 := by decide +kernel

private theorem box27686_3_gram802_run : box27686_3_gram801_left.bind (run row27686Orientation.signs 48 0x4310409884a743a7a487a387807387a1874190318490984084a79174819397839173807387a18741903184a08490a48098409174819397838073984387a184938193403198a084a0a940983087a380a38473a0739143a072a471a37143717031) = box27686_3_gram802_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x4310409884a743a7a487a387807387a1874190318490984084a79174819397839173807387a18741903184a08490a48098409174819397838073984387a184938193403198a084a0a940983087a380a38473a0739143a072a471a37143717031 box27686_3_gram802_run0_eq (box27686_3_gram802_run32_eq)

def box27686_3_gram802 : Tree 12 := .close 48 0x4310409884a743a7a487a387807387a1874190318490984084a79174819397839173807387a18741903184a08490a48098409174819397838073984387a184938193403198a084a0a940983087a380a38473a0739143a072a471a37143717031
private theorem box27686_3_gram802_checked : box27686_3_gram802.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram801_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram802_run (by decide +kernel)

private def box27686_3_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram801_right.bind (run row27686Orientation.signs 32 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a1984081939173847191749783807387a181939174978387a18193984063208493217380739143403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram803_run0 : Option (Grid 12) := box27686_3_gram803_run0Rows.map Grid.ofRows
private theorem box27686_3_gram803_run0_eq : (box27686_3_gram801_right.bind (run row27686Orientation.signs 32 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a1984081939173847191749783807387a181939174978387a18193984063208493217380739143403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031)) = box27686_3_gram803_run0 := by decide +kernel

private def box27686_3_gram803_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram803_run0.bind (run row27686Orientation.signs 32 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a19840819391738471))).map Grid.toRows)
private def box27686_3_gram803_run32 : Option (Grid 12) := box27686_3_gram803_run32Rows.map Grid.ofRows
private theorem box27686_3_gram803_run32_eq : (box27686_3_gram803_run0.bind (run row27686Orientation.signs 32 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a19840819391738471)) = box27686_3_gram803_run32 := by decide +kernel

private def box27686_3_gram803_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram803_run32.bind (run row27686Orientation.signs 6 0xb398b198b184917497838073))).map Grid.toRows)
private def box27686_3_gram803_run64 : Option (Grid 12) := box27686_3_gram803_run64Rows.map Grid.ofRows
private theorem box27686_3_gram803_run64_eq : (box27686_3_gram803_run32.bind (run row27686Orientation.signs 6 0xb398b198b184917497838073)) = box27686_3_gram803_run64 := by decide +kernel

private theorem box27686_3_gram803_run : box27686_3_gram801_right.bind (run row27686Orientation.signs 70 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a1984081939173847191749783807387a181939174978387a18193984063208493217380739143403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031) = box27686_3_gram803_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a1984081939173847191749783807387a181939174978387a18193984063208493217380739143403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031 box27686_3_gram803_run0_eq (run_from_eq row27686Orientation.signs 32 6 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a19840819391738471 box27686_3_gram803_run32_eq (box27686_3_gram803_run64_eq))

private def box27686_3_gram803_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram803_run64 0 0 1 10 (121703688875783) false).map Grid.toRows)
private def box27686_3_gram803_left : Option (Grid 12) := box27686_3_gram803_leftRows.map Grid.ofRows
private theorem box27686_3_gram803_left_eq : splitChild? row27686Orientation.signs box27686_3_gram803_run64 0 0 1 10 (121703688875783) false = box27686_3_gram803_left := by decide +kernel

private def box27686_3_gram803_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram803_run64 0 0 1 10 (121703688875783) true).map Grid.toRows)
private def box27686_3_gram803_right : Option (Grid 12) := box27686_3_gram803_rightRows.map Grid.ofRows
private theorem box27686_3_gram803_right_eq : splitChild? row27686Orientation.signs box27686_3_gram803_run64 0 0 1 10 (121703688875783) true = box27686_3_gram803_right := by decide +kernel

private def box27686_3_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram803_left.bind (run row27686Orientation.signs 32 0x21b8b19782b686a5b785b265b2a381939783827352739173a653635287a1ba81b781857153718741973184909840b398b198b59752b6b78595749174b2a381939783a27352739173807387a185a175a184a154a1ba81b781b57195718571a471a37187419731903184909840))).map Grid.toRows)
private def box27686_3_gram804_run0 : Option (Grid 12) := box27686_3_gram804_run0Rows.map Grid.ofRows
private theorem box27686_3_gram804_run0_eq : (box27686_3_gram803_left.bind (run row27686Orientation.signs 32 0x21b8b19782b686a5b785b265b2a381939783827352739173a653635287a1ba81b781857153718741973184909840b398b198b59752b6b78595749174b2a381939783a27352739173807387a185a175a184a154a1ba81b781b57195718571a471a37187419731903184909840)) = box27686_3_gram804_run0 := by decide +kernel

private def box27686_3_gram804_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram804_run0.bind (run row27686Orientation.signs 22 0x21b8b19782b686a5b785b265b2a381939783827352739173a653635287a1ba81b78185715371874197318490))).map Grid.toRows)
private def box27686_3_gram804_run32 : Option (Grid 12) := box27686_3_gram804_run32Rows.map Grid.ofRows
private theorem box27686_3_gram804_run32_eq : (box27686_3_gram804_run0.bind (run row27686Orientation.signs 22 0x21b8b19782b686a5b785b265b2a381939783827352739173a653635287a1ba81b78185715371874197318490)) = box27686_3_gram804_run32 := by decide +kernel

private theorem box27686_3_gram804_run : box27686_3_gram803_left.bind (run row27686Orientation.signs 54 0x21b8b19782b686a5b785b265b2a381939783827352739173a653635287a1ba81b781857153718741973184909840b398b198b59752b6b78595749174b2a381939783a27352739173807387a185a175a184a154a1ba81b781b57195718571a471a37187419731903184909840) = box27686_3_gram804_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x21b8b19782b686a5b785b265b2a381939783827352739173a653635287a1ba81b781857153718741973184909840b398b198b59752b6b78595749174b2a381939783a27352739173807387a185a175a184a154a1ba81b781b57195718571a471a37187419731903184909840 box27686_3_gram804_run0_eq (box27686_3_gram804_run32_eq)

def box27686_3_gram804 : Tree 12 := .close 54 0x21b8b19782b686a5b785b265b2a381939783827352739173a653635287a1ba81b781857153718741973184909840b398b198b59752b6b78595749174b2a381939783a27352739173807387a185a175a184a154a1ba81b781b57195718571a471a37187419731903184909840
private theorem box27686_3_gram804_checked : box27686_3_gram804.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram803_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram804_run (by decide +kernel)

private def box27686_3_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram803_right.bind (run row27686Orientation.signs 32 0x21b8b19882b686a5b26582735273a653b562b1626352615287a1857153719840213032a721a7b59752b6b2a38193a2735273917375a1ba81b781b57195718471a37197319031))).map Grid.toRows)
private def box27686_3_gram805_run0 : Option (Grid 12) := box27686_3_gram805_run0Rows.map Grid.ofRows
private theorem box27686_3_gram805_run0_eq : (box27686_3_gram803_right.bind (run row27686Orientation.signs 32 0x21b8b19882b686a5b26582735273a653b562b1626352615287a1857153719840213032a721a7b59752b6b2a38193a2735273917375a1ba81b781b57195718471a37197319031)) = box27686_3_gram805_run0 := by decide +kernel

private def box27686_3_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram805_run0.bind (run row27686Orientation.signs 3 0x21b8b19882b6))).map Grid.toRows)
private def box27686_3_gram805_run32 : Option (Grid 12) := box27686_3_gram805_run32Rows.map Grid.ofRows
private theorem box27686_3_gram805_run32_eq : (box27686_3_gram805_run0.bind (run row27686Orientation.signs 3 0x21b8b19882b6)) = box27686_3_gram805_run32 := by decide +kernel

private theorem box27686_3_gram805_run : box27686_3_gram803_right.bind (run row27686Orientation.signs 35 0x21b8b19882b686a5b26582735273a653b562b1626352615287a1857153719840213032a721a7b59752b6b2a38193a2735273917375a1ba81b781b57195718471a37197319031) = box27686_3_gram805_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x21b8b19882b686a5b26582735273a653b562b1626352615287a1857153719840213032a721a7b59752b6b2a38193a2735273917375a1ba81b781b57195718471a37197319031 box27686_3_gram805_run0_eq (box27686_3_gram805_run32_eq)

def box27686_3_gram805 : Tree 12 := .close 35 0x21b8b19882b686a5b26582735273a653b562b1626352615287a1857153719840213032a721a7b59752b6b2a38193a2735273917375a1ba81b781b57195718471a37197319031
private theorem box27686_3_gram805_checked : box27686_3_gram805.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram803_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram805_run (by decide +kernel)

def box27686_3_gram803 : Tree 12 := .split 70 0xb398b198b18491749783807387a1b7818471874190319840b198b19781939173b781847187419731903191749783b18387a1b79381939173b398b18491749783807387a1984081939173847191749783807387a181939174978387a18193984063208493217380739143403198a084a03270a94084a743a787a380a3a073a072607275a1a471a37143717031 1 10 (121703688875783) box27686_3_gram804 box27686_3_gram805
private theorem box27686_3_gram803_checked : box27686_3_gram803.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram801_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram803_run box27686_3_gram803_left_eq box27686_3_gram803_right_eq box27686_3_gram804_checked box27686_3_gram805_checked

def box27686_3_gram801 : Tree 12 := .split 2 0x40314371 1 7 (-50712489381561) box27686_3_gram802 box27686_3_gram803
private theorem box27686_3_gram801_checked : box27686_3_gram801.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram800_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram801_run box27686_3_gram801_left_eq box27686_3_gram801_right_eq box27686_3_gram802_checked box27686_3_gram803_checked

private def box27686_3_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram800_right.bind (run row27686Orientation.signs 2 0x92304031))).map Grid.toRows)
private def box27686_3_gram806_run0 : Option (Grid 12) := box27686_3_gram806_run0Rows.map Grid.ofRows
private theorem box27686_3_gram806_run0_eq : (box27686_3_gram800_right.bind (run row27686Orientation.signs 2 0x92304031)) = box27686_3_gram806_run0 := by decide +kernel

private theorem box27686_3_gram806_run : box27686_3_gram800_right.bind (run row27686Orientation.signs 2 0x92304031) = box27686_3_gram806_run0 :=
  box27686_3_gram806_run0_eq

private def box27686_3_gram806_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram806_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram806_left : Option (Grid 12) := box27686_3_gram806_leftRows.map Grid.ofRows
private theorem box27686_3_gram806_left_eq : splitChild? row27686Orientation.signs box27686_3_gram806_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram806_left := by decide +kernel

private def box27686_3_gram806_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram806_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram806_right : Option (Grid 12) := box27686_3_gram806_rightRows.map Grid.ofRows
private theorem box27686_3_gram806_right_eq : splitChild? row27686Orientation.signs box27686_3_gram806_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram806_right := by decide +kernel

private def box27686_3_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram806_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b7818731b398b198b7938193b18391739840b3989174978352738073984387a184a084938193807387a1403198a03270a94087a3a0738073914375a1a471a3715371437132717031))).map Grid.toRows)
private def box27686_3_gram807_run0 : Option (Grid 12) := box27686_3_gram807_run0Rows.map Grid.ofRows
private theorem box27686_3_gram807_run0_eq : (box27686_3_gram806_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b7818731b398b198b7938193b18391739840b3989174978352738073984387a184a084938193807387a1403198a03270a94087a3a0738073914375a1a471a3715371437132717031)) = box27686_3_gram807_run0 := by decide +kernel

private def box27686_3_gram807_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram807_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b753b7818731b398b198))).map Grid.toRows)
private def box27686_3_gram807_run32 : Option (Grid 12) := box27686_3_gram807_run32Rows.map Grid.ofRows
private theorem box27686_3_gram807_run32_eq : (box27686_3_gram807_run0.bind (run row27686Orientation.signs 8 0x52b6b573b273b753b7818731b398b198)) = box27686_3_gram807_run32 := by decide +kernel

private theorem box27686_3_gram807_run : box27686_3_gram806_left.bind (run row27686Orientation.signs 40 0x52b6b573b273b753b7818731b398b198b7938193b18391739840b3989174978352738073984387a184a084938193807387a1403198a03270a94087a3a0738073914375a1a471a3715371437132717031) = box27686_3_gram807_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x52b6b573b273b753b7818731b398b198b7938193b18391739840b3989174978352738073984387a184a084938193807387a1403198a03270a94087a3a0738073914375a1a471a3715371437132717031 box27686_3_gram807_run0_eq (box27686_3_gram807_run32_eq)

def box27686_3_gram807 : Tree 12 := .close 40 0x52b6b573b273b753b7818731b398b198b7938193b18391739840b3989174978352738073984387a184a084938193807387a1403198a03270a94087a3a0738073914375a1a471a3715371437132717031
private theorem box27686_3_gram807_checked : box27686_3_gram807.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram806_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram807_run (by decide +kernel)

private def box27686_3_gram808_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram806_right.bind (run row27686Orientation.signs 32 0x819391749783b18387a181939731b3989174978387a19840819384a091749783807387a181939174978387a181939174978387a1a2712130849381939143403198a03270a94043a732a780a3a273a073a0726072a471a37143717031))).map Grid.toRows)
private def box27686_3_gram808_run0 : Option (Grid 12) := box27686_3_gram808_run0Rows.map Grid.ofRows
private theorem box27686_3_gram808_run0_eq : (box27686_3_gram806_right.bind (run row27686Orientation.signs 32 0x819391749783b18387a181939731b3989174978387a19840819384a091749783807387a181939174978387a181939174978387a1a2712130849381939143403198a03270a94043a732a780a3a273a073a0726072a471a37143717031)) = box27686_3_gram808_run0 := by decide +kernel

private def box27686_3_gram808_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram808_run0.bind (run row27686Orientation.signs 14 0x819391749783b18387a181939731b3989174978387a19840819384a0))).map Grid.toRows)
private def box27686_3_gram808_run32 : Option (Grid 12) := box27686_3_gram808_run32Rows.map Grid.ofRows
private theorem box27686_3_gram808_run32_eq : (box27686_3_gram808_run0.bind (run row27686Orientation.signs 14 0x819391749783b18387a181939731b3989174978387a19840819384a0)) = box27686_3_gram808_run32 := by decide +kernel

private theorem box27686_3_gram808_run : box27686_3_gram806_right.bind (run row27686Orientation.signs 46 0x819391749783b18387a181939731b3989174978387a19840819384a091749783807387a181939174978387a181939174978387a1a2712130849381939143403198a03270a94043a732a780a3a273a073a0726072a471a37143717031) = box27686_3_gram808_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x819391749783b18387a181939731b3989174978387a19840819384a091749783807387a181939174978387a181939174978387a1a2712130849381939143403198a03270a94043a732a780a3a273a073a0726072a471a37143717031 box27686_3_gram808_run0_eq (box27686_3_gram808_run32_eq)

private def box27686_3_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram808_run32 0 0 1 10 (121703688875783) false).map Grid.toRows)
private def box27686_3_gram808_left : Option (Grid 12) := box27686_3_gram808_leftRows.map Grid.ofRows
private theorem box27686_3_gram808_left_eq : splitChild? row27686Orientation.signs box27686_3_gram808_run32 0 0 1 10 (121703688875783) false = box27686_3_gram808_left := by decide +kernel

private def box27686_3_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram808_run32 0 0 1 10 (121703688875783) true).map Grid.toRows)
private def box27686_3_gram808_right : Option (Grid 12) := box27686_3_gram808_rightRows.map Grid.ofRows
private theorem box27686_3_gram808_right_eq : splitChild? row27686Orientation.signs box27686_3_gram808_run32 0 0 1 10 (121703688875783) true = box27686_3_gram808_right := by decide +kernel

private def box27686_3_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram808_left.bind (run row27686Orientation.signs 32 0xb562b2818271218082a7b597b19752b6b2a3819352739173b79287a1ba81b781b571957153718741973184a092a08490a980b198b197b184a9749174b7939783b1838173a073807387a175a1b781a471a371a2718741))).map Grid.toRows)
private def box27686_3_gram809_run0 : Option (Grid 12) := box27686_3_gram809_run0Rows.map Grid.ofRows
private theorem box27686_3_gram809_run0_eq : (box27686_3_gram808_left.bind (run row27686Orientation.signs 32 0xb562b2818271218082a7b597b19752b6b2a3819352739173b79287a1ba81b781b571957153718741973184a092a08490a980b198b197b184a9749174b7939783b1838173a073807387a175a1b781a471a371a2718741)) = box27686_3_gram809_run0 := by decide +kernel

private def box27686_3_gram809_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram809_run0.bind (run row27686Orientation.signs 11 0xb562b2818271218082a7b597b19752b6b2a381935273))).map Grid.toRows)
private def box27686_3_gram809_run32 : Option (Grid 12) := box27686_3_gram809_run32Rows.map Grid.ofRows
private theorem box27686_3_gram809_run32_eq : (box27686_3_gram809_run0.bind (run row27686Orientation.signs 11 0xb562b2818271218082a7b597b19752b6b2a381935273)) = box27686_3_gram809_run32 := by decide +kernel

private theorem box27686_3_gram809_run : box27686_3_gram808_left.bind (run row27686Orientation.signs 43 0xb562b2818271218082a7b597b19752b6b2a3819352739173b79287a1ba81b781b571957153718741973184a092a08490a980b198b197b184a9749174b7939783b1838173a073807387a175a1b781a471a371a2718741) = box27686_3_gram809_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb562b2818271218082a7b597b19752b6b2a3819352739173b79287a1ba81b781b571957153718741973184a092a08490a980b198b197b184a9749174b7939783b1838173a073807387a175a1b781a471a371a2718741 box27686_3_gram809_run0_eq (box27686_3_gram809_run32_eq)

def box27686_3_gram809 : Tree 12 := .close 43 0xb562b2818271218082a7b597b19752b6b2a3819352739173b79287a1ba81b781b571957153718741973184a092a08490a980b198b197b184a9749174b7939783b1838173a073807387a175a1b781a471a371a2718741
private theorem box27686_3_gram809_checked : box27686_3_gram809.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram808_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram809_run (by decide +kernel)

private def box27686_3_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram808_right.bind (run row27686Orientation.signs 32 0x86426471827142718261762164802130321086b996b821a761a596726472a271973142314031a621862184a092a08490a9809840213043a782a742a732a721a761a591749783a2738273a07380737692967287a1a471a371874192a0a980))).map Grid.toRows)
private def box27686_3_gram810_run0 : Option (Grid 12) := box27686_3_gram810_run0Rows.map Grid.ofRows
private theorem box27686_3_gram810_run0_eq : (box27686_3_gram808_right.bind (run row27686Orientation.signs 32 0x86426471827142718261762164802130321086b996b821a761a596726472a271973142314031a621862184a092a08490a9809840213043a782a742a732a721a761a591749783a2738273a07380737692967287a1a471a371874192a0a980)) = box27686_3_gram810_run0 := by decide +kernel

private def box27686_3_gram810_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram810_run0.bind (run row27686Orientation.signs 15 0x86426471827142718261762164802130321086b996b821a761a596726472))).map Grid.toRows)
private def box27686_3_gram810_run32 : Option (Grid 12) := box27686_3_gram810_run32Rows.map Grid.ofRows
private theorem box27686_3_gram810_run32_eq : (box27686_3_gram810_run0.bind (run row27686Orientation.signs 15 0x86426471827142718261762164802130321086b996b821a761a596726472)) = box27686_3_gram810_run32 := by decide +kernel

private theorem box27686_3_gram810_run : box27686_3_gram808_right.bind (run row27686Orientation.signs 47 0x86426471827142718261762164802130321086b996b821a761a596726472a271973142314031a621862184a092a08490a9809840213043a782a742a732a721a761a591749783a2738273a07380737692967287a1a471a371874192a0a980) = box27686_3_gram810_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x86426471827142718261762164802130321086b996b821a761a596726472a271973142314031a621862184a092a08490a9809840213043a782a742a732a721a761a591749783a2738273a07380737692967287a1a471a371874192a0a980 box27686_3_gram810_run0_eq (box27686_3_gram810_run32_eq)

def box27686_3_gram810 : Tree 12 := .close 47 0x86426471827142718261762164802130321086b996b821a761a596726472a271973142314031a621862184a092a08490a9809840213043a782a742a732a721a761a591749783a2738273a07380737692967287a1a471a371874192a0a980
private theorem box27686_3_gram810_checked : box27686_3_gram810.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram808_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram810_run (by decide +kernel)

def box27686_3_gram808 : Tree 12 := .split 46 0x819391749783b18387a181939731b3989174978387a19840819384a091749783807387a181939174978387a181939174978387a1a2712130849381939143403198a03270a94043a732a780a3a273a073a0726072a471a37143717031 1 10 (121703688875783) box27686_3_gram809 box27686_3_gram810
private theorem box27686_3_gram808_checked : box27686_3_gram808.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram806_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram808_run box27686_3_gram808_left_eq box27686_3_gram808_right_eq box27686_3_gram809_checked box27686_3_gram810_checked

def box27686_3_gram806 : Tree 12 := .split 2 0x92304031 1 7 (-50712489381561) box27686_3_gram807 box27686_3_gram808
private theorem box27686_3_gram806_checked : box27686_3_gram806.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram800_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram806_run box27686_3_gram806_left_eq box27686_3_gram806_right_eq box27686_3_gram807_checked box27686_3_gram808_checked

def box27686_3_gram800 : Tree 12 := .split 7 0xa05143a7507375a1a471a371a941 3 7 (95474591658269) box27686_3_gram801 box27686_3_gram806
private theorem box27686_3_gram800_checked : box27686_3_gram800.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram799_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram800_run box27686_3_gram800_left_eq box27686_3_gram800_right_eq box27686_3_gram801_checked box27686_3_gram806_checked

private def box27686_3_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram799_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1))).map Grid.toRows)
private def box27686_3_gram811_run0 : Option (Grid 12) := box27686_3_gram811_run0Rows.map Grid.ofRows
private theorem box27686_3_gram811_run0_eq : (box27686_3_gram799_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1)) = box27686_3_gram811_run0 := by decide +kernel

private theorem box27686_3_gram811_run : box27686_3_gram799_right.bind (run row27686Orientation.signs 4 0x705161a5507375a1) = box27686_3_gram811_run0 :=
  box27686_3_gram811_run0_eq

private def box27686_3_gram811_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram811_run0 0 0 3 7 (95474591658269) false).map Grid.toRows)
private def box27686_3_gram811_left : Option (Grid 12) := box27686_3_gram811_leftRows.map Grid.ofRows
private theorem box27686_3_gram811_left_eq : splitChild? row27686Orientation.signs box27686_3_gram811_run0 0 0 3 7 (95474591658269) false = box27686_3_gram811_left := by decide +kernel

private def box27686_3_gram811_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram811_run0 0 0 3 7 (95474591658269) true).map Grid.toRows)
private def box27686_3_gram811_right : Option (Grid 12) := box27686_3_gram811_rightRows.map Grid.ofRows
private theorem box27686_3_gram811_right_eq : splitChild? row27686Orientation.signs box27686_3_gram811_run0 0 0 3 7 (95474591658269) true = box27686_3_gram811_right := by decide +kernel

private def box27686_3_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram811_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031))).map Grid.toRows)
private def box27686_3_gram812_run0 : Option (Grid 12) := box27686_3_gram812_run0Rows.map Grid.ofRows
private theorem box27686_3_gram812_run0_eq : (box27686_3_gram811_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031)) = box27686_3_gram812_run0 := by decide +kernel

private theorem box27686_3_gram812_run : box27686_3_gram811_left.bind (run row27686Orientation.signs 4 0x327032a7a3717031) = box27686_3_gram812_run0 :=
  box27686_3_gram812_run0_eq

private def box27686_3_gram812_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram812_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram812_left : Option (Grid 12) := box27686_3_gram812_leftRows.map Grid.ofRows
private theorem box27686_3_gram812_left_eq : splitChild? row27686Orientation.signs box27686_3_gram812_run0 0 0 1 10 (145367422040525) false = box27686_3_gram812_left := by decide +kernel

private def box27686_3_gram812_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram812_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram812_right : Option (Grid 12) := box27686_3_gram812_rightRows.map Grid.ofRows
private theorem box27686_3_gram812_right_eq : splitChild? row27686Orientation.signs box27686_3_gram812_run0 0 0 1 10 (145367422040525) true = box27686_3_gram812_right := by decide +kernel

private def box27686_3_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram812_left.bind (run row27686Orientation.signs 7 0x327070a2a273a0515031537175a1))).map Grid.toRows)
private def box27686_3_gram813_run0 : Option (Grid 12) := box27686_3_gram813_run0Rows.map Grid.ofRows
private theorem box27686_3_gram813_run0_eq : (box27686_3_gram812_left.bind (run row27686Orientation.signs 7 0x327070a2a273a0515031537175a1)) = box27686_3_gram813_run0 := by decide +kernel

private theorem box27686_3_gram813_run : box27686_3_gram812_left.bind (run row27686Orientation.signs 7 0x327070a2a273a0515031537175a1) = box27686_3_gram813_run0 :=
  box27686_3_gram813_run0_eq

private def box27686_3_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram813_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram813_left : Option (Grid 12) := box27686_3_gram813_leftRows.map Grid.ofRows
private theorem box27686_3_gram813_left_eq : splitChild? row27686Orientation.signs box27686_3_gram813_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram813_left := by decide +kernel

private def box27686_3_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram813_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram813_right : Option (Grid 12) := box27686_3_gram813_rightRows.map Grid.ofRows
private theorem box27686_3_gram813_right_eq : splitChild? row27686Orientation.signs box27686_3_gram813_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram813_right := by decide +kernel

private def box27686_3_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram813_left.bind (run row27686Orientation.signs 32 0x409884a798b696a586a58573807387a1957185718741a62198a084a0a9409740213061a5217484938193a9839783a27380739843954391435471427142314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031))).map Grid.toRows)
private def box27686_3_gram814_run0 : Option (Grid 12) := box27686_3_gram814_run0Rows.map Grid.ofRows
private theorem box27686_3_gram814_run0_eq : (box27686_3_gram813_left.bind (run row27686Orientation.signs 32 0x409884a798b696a586a58573807387a1957185718741a62198a084a0a9409740213061a5217484938193a9839783a27380739843954391435471427142314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031)) = box27686_3_gram814_run0 := by decide +kernel

private def box27686_3_gram814_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram814_run0.bind (run row27686Orientation.signs 21 0x409884a798b696a586a58573807387a1957185718741a62198a084a0a9409740213061a5217484938193))).map Grid.toRows)
private def box27686_3_gram814_run32 : Option (Grid 12) := box27686_3_gram814_run32Rows.map Grid.ofRows
private theorem box27686_3_gram814_run32_eq : (box27686_3_gram814_run0.bind (run row27686Orientation.signs 21 0x409884a798b696a586a58573807387a1957185718741a62198a084a0a9409740213061a5217484938193)) = box27686_3_gram814_run32 := by decide +kernel

private theorem box27686_3_gram814_run : box27686_3_gram813_left.bind (run row27686Orientation.signs 53 0x409884a798b696a586a58573807387a1957185718741a62198a084a0a9409740213061a5217484938193a9839783a27380739843954391435471427142314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031) = box27686_3_gram814_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x409884a798b696a586a58573807387a1957185718741a62198a084a0a9409740213061a5217484938193a9839783a27380739843954391435471427142314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031 box27686_3_gram814_run0_eq (box27686_3_gram814_run32_eq)

def box27686_3_gram814 : Tree 12 := .close 53 0x409884a798b696a586a58573807387a1957185718741a62198a084a0a9409740213061a5217484938193a9839783a27380739843954391435471427142314031a62198a084a084903270a9409840213084a743a742a732a787a380a3a273a07375a1a471a37153717031
private theorem box27686_3_gram814_checked : box27686_3_gram814.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram813_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram814_run (by decide +kernel)

private def box27686_3_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram813_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372a27132a0213032a721a7a273a072a3717031))).map Grid.toRows)
private def box27686_3_gram815_run0 : Option (Grid 12) := box27686_3_gram815_run0Rows.map Grid.ofRows
private theorem box27686_3_gram815_run0_eq : (box27686_3_gram813_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372a27132a0213032a721a7a273a072a3717031)) = box27686_3_gram815_run0 := by decide +kernel

private theorem box27686_3_gram815_run : box27686_3_gram813_right.bind (run row27686Orientation.signs 13 0x312021a7a273a372a27132a0213032a721a7a273a072a3717031) = box27686_3_gram815_run0 :=
  box27686_3_gram815_run0_eq

def box27686_3_gram815 : Tree 12 := .close 13 0x312021a7a273a372a27132a0213032a721a7a273a072a3717031
private theorem box27686_3_gram815_checked : box27686_3_gram815.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram813_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram815_run (by decide +kernel)

def box27686_3_gram813 : Tree 12 := .split 7 0x327070a2a273a0515031537175a1 1 7 (-50712489381561) box27686_3_gram814 box27686_3_gram815
private theorem box27686_3_gram813_checked : box27686_3_gram813.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram812_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram813_run box27686_3_gram813_left_eq box27686_3_gram813_right_eq box27686_3_gram814_checked box27686_3_gram815_checked

private def box27686_3_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram812_right.bind (run row27686Orientation.signs 32 0x817681a561a587a385a38573a372a6217621a3212130321032a721a761a587a3a273a372a621a3212130321021a761a5a273a3723271a621213032a761a5a273a371))).map Grid.toRows)
private def box27686_3_gram816_run0 : Option (Grid 12) := box27686_3_gram816_run0Rows.map Grid.ofRows
private theorem box27686_3_gram816_run0_eq : (box27686_3_gram812_right.bind (run row27686Orientation.signs 32 0x817681a561a587a385a38573a372a6217621a3212130321032a721a761a587a3a273a372a621a3212130321021a761a5a273a3723271a621213032a761a5a273a371)) = box27686_3_gram816_run0 := by decide +kernel

private def box27686_3_gram816_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram816_run0.bind (run row27686Orientation.signs 1 0x8176))).map Grid.toRows)
private def box27686_3_gram816_run32 : Option (Grid 12) := box27686_3_gram816_run32Rows.map Grid.ofRows
private theorem box27686_3_gram816_run32_eq : (box27686_3_gram816_run0.bind (run row27686Orientation.signs 1 0x8176)) = box27686_3_gram816_run32 := by decide +kernel

private theorem box27686_3_gram816_run : box27686_3_gram812_right.bind (run row27686Orientation.signs 33 0x817681a561a587a385a38573a372a6217621a3212130321032a721a761a587a3a273a372a621a3212130321021a761a5a273a3723271a621213032a761a5a273a371) = box27686_3_gram816_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x817681a561a587a385a38573a372a6217621a3212130321032a721a761a587a3a273a372a621a3212130321021a761a5a273a3723271a621213032a761a5a273a371 box27686_3_gram816_run0_eq (box27686_3_gram816_run32_eq)

def box27686_3_gram816 : Tree 12 := .close 33 0x817681a561a587a385a38573a372a6217621a3212130321032a721a761a587a3a273a372a621a3212130321021a761a5a273a3723271a621213032a761a5a273a371
private theorem box27686_3_gram816_checked : box27686_3_gram816.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram812_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram816_run (by decide +kernel)

def box27686_3_gram812 : Tree 12 := .split 4 0x327032a7a3717031 1 10 (145367422040525) box27686_3_gram813 box27686_3_gram816
private theorem box27686_3_gram812_checked : box27686_3_gram812.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram811_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram812_run box27686_3_gram812_left_eq box27686_3_gram812_right_eq box27686_3_gram813_checked box27686_3_gram816_checked

private def box27686_3_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram811_right.bind (run row27686Orientation.signs 8 0x21305031327032a7a273a37153717031))).map Grid.toRows)
private def box27686_3_gram817_run0 : Option (Grid 12) := box27686_3_gram817_run0Rows.map Grid.ofRows
private theorem box27686_3_gram817_run0_eq : (box27686_3_gram811_right.bind (run row27686Orientation.signs 8 0x21305031327032a7a273a37153717031)) = box27686_3_gram817_run0 := by decide +kernel

private theorem box27686_3_gram817_run : box27686_3_gram811_right.bind (run row27686Orientation.signs 8 0x21305031327032a7a273a37153717031) = box27686_3_gram817_run0 :=
  box27686_3_gram817_run0_eq

private def box27686_3_gram817_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram817_run0 0 0 1 10 (145367422040525) false).map Grid.toRows)
private def box27686_3_gram817_left : Option (Grid 12) := box27686_3_gram817_leftRows.map Grid.ofRows
private theorem box27686_3_gram817_left_eq : splitChild? row27686Orientation.signs box27686_3_gram817_run0 0 0 1 10 (145367422040525) false = box27686_3_gram817_left := by decide +kernel

private def box27686_3_gram817_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram817_run0 0 0 1 10 (145367422040525) true).map Grid.toRows)
private def box27686_3_gram817_right : Option (Grid 12) := box27686_3_gram817_rightRows.map Grid.ofRows
private theorem box27686_3_gram817_right_eq : splitChild? row27686Orientation.signs box27686_3_gram817_run0 0 0 1 10 (145367422040525) true = box27686_3_gram817_right := by decide +kernel

private def box27686_3_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram817_left.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a380a38573a073a382a372a671a271876182614031762182a032a0213086b943a7957661a59675a67196719571a271762198a032a0a9409540213032a761a58073975370a2a351a0515031a6219540213061a59143537154314031a62132a043a775a154a1a471a371a271a051))).map Grid.toRows)
private def box27686_3_gram818_run0 : Option (Grid 12) := box27686_3_gram818_run0Rows.map Grid.ofRows
private theorem box27686_3_gram818_run0_eq : (box27686_3_gram817_left.bind (run row27686Orientation.signs 32 0x409884a798b686a5967587a380a38573a073a382a372a671a271876182614031762182a032a0213086b943a7957661a59675a67196719571a271762198a032a0a9409540213032a761a58073975370a2a351a0515031a6219540213061a59143537154314031a62132a043a775a154a1a471a371a271a051)) = box27686_3_gram818_run0 := by decide +kernel

private def box27686_3_gram818_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram818_run0.bind (run row27686Orientation.signs 28 0x409884a798b686a5967587a380a38573a073a382a372a671a271876182614031762182a032a0213086b943a7957661a59675a67196719571))).map Grid.toRows)
private def box27686_3_gram818_run32 : Option (Grid 12) := box27686_3_gram818_run32Rows.map Grid.ofRows
private theorem box27686_3_gram818_run32_eq : (box27686_3_gram818_run0.bind (run row27686Orientation.signs 28 0x409884a798b686a5967587a380a38573a073a382a372a671a271876182614031762182a032a0213086b943a7957661a59675a67196719571)) = box27686_3_gram818_run32 := by decide +kernel

private theorem box27686_3_gram818_run : box27686_3_gram817_left.bind (run row27686Orientation.signs 60 0x409884a798b686a5967587a380a38573a073a382a372a671a271876182614031762182a032a0213086b943a7957661a59675a67196719571a271762198a032a0a9409540213032a761a58073975370a2a351a0515031a6219540213061a59143537154314031a62132a043a775a154a1a471a371a271a051) = box27686_3_gram818_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x409884a798b686a5967587a380a38573a073a382a372a671a271876182614031762182a032a0213086b943a7957661a59675a67196719571a271762198a032a0a9409540213032a761a58073975370a2a351a0515031a6219540213061a59143537154314031a62132a043a775a154a1a471a371a271a051 box27686_3_gram818_run0_eq (box27686_3_gram818_run32_eq)

def box27686_3_gram818 : Tree 12 := .close 60 0x409884a798b686a5967587a380a38573a073a382a372a671a271876182614031762182a032a0213086b943a7957661a59675a67196719571a271762198a032a0a9409540213032a761a58073975370a2a351a0515031a6219540213061a59143537154314031a62132a043a775a154a1a471a371a271a051
private theorem box27686_3_gram818_checked : box27686_3_gram818.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram817_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram818_run (by decide +kernel)

private def box27686_3_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram817_right.bind (run row27686Orientation.signs 14 0x312032a721a7a273a372a2713271a3515321213032a7527375a1a351))).map Grid.toRows)
private def box27686_3_gram819_run0 : Option (Grid 12) := box27686_3_gram819_run0Rows.map Grid.ofRows
private theorem box27686_3_gram819_run0_eq : (box27686_3_gram817_right.bind (run row27686Orientation.signs 14 0x312032a721a7a273a372a2713271a3515321213032a7527375a1a351)) = box27686_3_gram819_run0 := by decide +kernel

private theorem box27686_3_gram819_run : box27686_3_gram817_right.bind (run row27686Orientation.signs 14 0x312032a721a7a273a372a2713271a3515321213032a7527375a1a351) = box27686_3_gram819_run0 :=
  box27686_3_gram819_run0_eq

def box27686_3_gram819 : Tree 12 := .close 14 0x312032a721a7a273a372a2713271a3515321213032a7527375a1a351
private theorem box27686_3_gram819_checked : box27686_3_gram819.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram817_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram819_run (by decide +kernel)

def box27686_3_gram817 : Tree 12 := .split 8 0x21305031327032a7a273a37153717031 1 10 (145367422040525) box27686_3_gram818 box27686_3_gram819
private theorem box27686_3_gram817_checked : box27686_3_gram817.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram811_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram817_run box27686_3_gram817_left_eq box27686_3_gram817_right_eq box27686_3_gram818_checked box27686_3_gram819_checked

def box27686_3_gram811 : Tree 12 := .split 4 0x705161a5507375a1 3 7 (95474591658269) box27686_3_gram812 box27686_3_gram817
private theorem box27686_3_gram811_checked : box27686_3_gram811.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram799_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram811_run box27686_3_gram811_left_eq box27686_3_gram811_right_eq box27686_3_gram812_checked box27686_3_gram817_checked

def box27686_3_gram799 : Tree 12 := .split 3 0x954154717031 1 10 (133535555458154) box27686_3_gram800 box27686_3_gram811
theorem box27686_3_gram799_checked : box27686_3_gram799.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram798_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram799_run box27686_3_gram799_left_eq box27686_3_gram799_right_eq box27686_3_gram800_checked box27686_3_gram811_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
