module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1873_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031))).map Grid.toRows)
private def box27686_23_gram1874_run0 : Option (Grid 12) := box27686_23_gram1874_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1874_run0_eq : (box27686_23_gram1873_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031)) = box27686_23_gram1874_run0 := by decide +kernel

private theorem box27686_23_gram1874_run : box27686_23_gram1873_left.bind (run row27686Orientation.signs 5 0x9230327043a7a3717031) = box27686_23_gram1874_run0 :=
  box27686_23_gram1874_run0_eq

private def box27686_23_gram1874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1874_run0 0 0 1 7 (-60200440474821) false).map Grid.toRows)
private def box27686_23_gram1874_left : Option (Grid 12) := box27686_23_gram1874_leftRows.map Grid.ofRows
private theorem box27686_23_gram1874_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1874_run0 0 0 1 7 (-60200440474821) false = box27686_23_gram1874_left := by decide +kernel

private def box27686_23_gram1874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1874_run0 0 0 1 7 (-60200440474821) true).map Grid.toRows)
private def box27686_23_gram1874_right : Option (Grid 12) := box27686_23_gram1874_rightRows.map Grid.ofRows
private theorem box27686_23_gram1874_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1874_run0 0 0 1 7 (-60200440474821) true = box27686_23_gram1874_right := by decide +kernel

private def box27686_23_gram1875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1874_left.bind (run row27686Orientation.signs 6 0x40315073914375a143717031))).map Grid.toRows)
private def box27686_23_gram1875_run0 : Option (Grid 12) := box27686_23_gram1875_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1875_run0_eq : (box27686_23_gram1874_left.bind (run row27686Orientation.signs 6 0x40315073914375a143717031)) = box27686_23_gram1875_run0 := by decide +kernel

private theorem box27686_23_gram1875_run : box27686_23_gram1874_left.bind (run row27686Orientation.signs 6 0x40315073914375a143717031) = box27686_23_gram1875_run0 :=
  box27686_23_gram1875_run0_eq

private def box27686_23_gram1875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1875_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1875_left : Option (Grid 12) := box27686_23_gram1875_leftRows.map Grid.ofRows
private theorem box27686_23_gram1875_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1875_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1875_left := by decide +kernel

private def box27686_23_gram1875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1875_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1875_right : Option (Grid 12) := box27686_23_gram1875_rightRows.map Grid.ofRows
private theorem box27686_23_gram1875_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1875_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1875_right := by decide +kernel

private def box27686_23_gram1876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1875_left.bind (run row27686Orientation.signs 32 0x917481939783917387419174978387a1847187418193917384719174978387a1819391739174978387a1874181939173978387a184a18471874181939840849398a084a08073a94084a787a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1876_run0 : Option (Grid 12) := box27686_23_gram1876_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1876_run0_eq : (box27686_23_gram1875_left.bind (run row27686Orientation.signs 32 0x917481939783917387419174978387a1847187418193917384719174978387a1819391739174978387a1874181939173978387a184a18471874181939840849398a084a08073a94084a787a3a07375a1a471a371a051)) = box27686_23_gram1876_run0 := by decide +kernel

private def box27686_23_gram1876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1876_run0.bind (run row27686Orientation.signs 11 0x917481939783917387419174978387a1847187418193))).map Grid.toRows)
private def box27686_23_gram1876_run32 : Option (Grid 12) := box27686_23_gram1876_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1876_run32_eq : (box27686_23_gram1876_run0.bind (run row27686Orientation.signs 11 0x917481939783917387419174978387a1847187418193)) = box27686_23_gram1876_run32 := by decide +kernel

private theorem box27686_23_gram1876_run : box27686_23_gram1875_left.bind (run row27686Orientation.signs 43 0x917481939783917387419174978387a1847187418193917384719174978387a1819391739174978387a1874181939173978387a184a18471874181939840849398a084a08073a94084a787a3a07375a1a471a371a051) = box27686_23_gram1876_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x917481939783917387419174978387a1847187418193917384719174978387a1819391739174978387a1874181939173978387a184a18471874181939840849398a084a08073a94084a787a3a07375a1a471a371a051 box27686_23_gram1876_run0_eq (box27686_23_gram1876_run32_eq)

private def box27686_23_gram1876_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1876_run32 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1876_left : Option (Grid 12) := box27686_23_gram1876_leftRows.map Grid.ofRows
private theorem box27686_23_gram1876_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1876_run32 0 0 3 7 (72105086089915) false = box27686_23_gram1876_left := by decide +kernel

private def box27686_23_gram1876_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1876_run32 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1876_right : Option (Grid 12) := box27686_23_gram1876_rightRows.map Grid.ofRows
private theorem box27686_23_gram1876_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1876_run32 0 0 3 7 (72105086089915) true = box27686_23_gram1876_right := by decide +kernel

private def box27686_23_gram1877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1876_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a5a9748193987382739173967287a1957187419731a621862161a5917492a38193978382739173a653635287a1917481939783a273527391732173637287a132709840917484938193a983978376539143637287a1a3715371437187417031))).map Grid.toRows)
private def box27686_23_gram1877_run0 : Option (Grid 12) := box27686_23_gram1877_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1877_run0_eq : (box27686_23_gram1876_left.bind (run row27686Orientation.signs 32 0x862186b996b896a561a5a9748193987382739173967287a1957187419731a621862161a5917492a38193978382739173a653635287a1917481939783a273527391732173637287a132709840917484938193a983978376539143637287a1a3715371437187417031)) = box27686_23_gram1877_run0 := by decide +kernel

private def box27686_23_gram1877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1877_run0.bind (run row27686Orientation.signs 20 0x862186b996b896a561a5a9748193987382739173967287a1957187419731a621862161a5917492a3))).map Grid.toRows)
private def box27686_23_gram1877_run32 : Option (Grid 12) := box27686_23_gram1877_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1877_run32_eq : (box27686_23_gram1877_run0.bind (run row27686Orientation.signs 20 0x862186b996b896a561a5a9748193987382739173967287a1957187419731a621862161a5917492a3)) = box27686_23_gram1877_run32 := by decide +kernel

private theorem box27686_23_gram1877_run : box27686_23_gram1876_left.bind (run row27686Orientation.signs 52 0x862186b996b896a561a5a9748193987382739173967287a1957187419731a621862161a5917492a38193978382739173a653635287a1917481939783a273527391732173637287a132709840917484938193a983978376539143637287a1a3715371437187417031) = box27686_23_gram1877_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x862186b996b896a561a5a9748193987382739173967287a1957187419731a621862161a5917492a38193978382739173a653635287a1917481939783a273527391732173637287a132709840917484938193a983978376539143637287a1a3715371437187417031 box27686_23_gram1877_run0_eq (box27686_23_gram1877_run32_eq)

def box27686_23_gram1877 : Tree 12 := .close 52 0x862186b996b896a561a5a9748193987382739173967287a1957187419731a621862161a5917492a38193978382739173a653635287a1917481939783a273527391732173637287a132709840917484938193a983978376539143637287a1a3715371437187417031
private theorem box27686_23_gram1877_checked : box27686_23_gram1877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1876_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1877_run (by decide +kernel)

private def box27686_23_gram1878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1876_right.bind (run row27686Orientation.signs 32 0xb7959783b753b56287a1b781b281957182718741973184909840b398b198b184917481939783b183987382739173807387a1847187419731903184909840b3989174b79381939783527391732173807387a1847187419031403132a03270984091748493819397839173a07387a18471a371537143717031))).map Grid.toRows)
private def box27686_23_gram1878_run0 : Option (Grid 12) := box27686_23_gram1878_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1878_run0_eq : (box27686_23_gram1876_right.bind (run row27686Orientation.signs 32 0xb7959783b753b56287a1b781b281957182718741973184909840b398b198b184917481939783b183987382739173807387a1847187419731903184909840b3989174b79381939783527391732173807387a1847187419031403132a03270984091748493819397839173a07387a18471a371537143717031)) = box27686_23_gram1878_run0 := by decide +kernel

private def box27686_23_gram1878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1878_run0.bind (run row27686Orientation.signs 28 0xb7959783b753b56287a1b781b281957182718741973184909840b398b198b184917481939783b183987382739173807387a1847187419731))).map Grid.toRows)
private def box27686_23_gram1878_run32 : Option (Grid 12) := box27686_23_gram1878_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1878_run32_eq : (box27686_23_gram1878_run0.bind (run row27686Orientation.signs 28 0xb7959783b753b56287a1b781b281957182718741973184909840b398b198b184917481939783b183987382739173807387a1847187419731)) = box27686_23_gram1878_run32 := by decide +kernel

private theorem box27686_23_gram1878_run : box27686_23_gram1876_right.bind (run row27686Orientation.signs 60 0xb7959783b753b56287a1b781b281957182718741973184909840b398b198b184917481939783b183987382739173807387a1847187419731903184909840b3989174b79381939783527391732173807387a1847187419031403132a03270984091748493819397839173a07387a18471a371537143717031) = box27686_23_gram1878_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb7959783b753b56287a1b781b281957182718741973184909840b398b198b184917481939783b183987382739173807387a1847187419731903184909840b3989174b79381939783527391732173807387a1847187419031403132a03270984091748493819397839173a07387a18471a371537143717031 box27686_23_gram1878_run0_eq (box27686_23_gram1878_run32_eq)

def box27686_23_gram1878 : Tree 12 := .close 60 0xb7959783b753b56287a1b781b281957182718741973184909840b398b198b184917481939783b183987382739173807387a1847187419731903184909840b3989174b79381939783527391732173807387a1847187419031403132a03270984091748493819397839173a07387a18471a371537143717031
private theorem box27686_23_gram1878_checked : box27686_23_gram1878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1876_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1878_run (by decide +kernel)

def box27686_23_gram1876 : Tree 12 := .split 43 0x917481939783917387419174978387a1847187418193917384719174978387a1819391739174978387a1874181939173978387a184a18471874181939840849398a084a08073a94084a787a3a07375a1a471a371a051 3 7 (72105086089915) box27686_23_gram1877 box27686_23_gram1878
private theorem box27686_23_gram1876_checked : box27686_23_gram1876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1875_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1876_run box27686_23_gram1876_left_eq box27686_23_gram1876_right_eq box27686_23_gram1877_checked box27686_23_gram1878_checked

private def box27686_23_gram1879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1875_right.bind (run row27686Orientation.signs 21 0x7653637276536372765363729840849380735371984084a7a67587a380a387a175a182a1a471a371a051))).map Grid.toRows)
private def box27686_23_gram1879_run0 : Option (Grid 12) := box27686_23_gram1879_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1879_run0_eq : (box27686_23_gram1875_right.bind (run row27686Orientation.signs 21 0x7653637276536372765363729840849380735371984084a7a67587a380a387a175a182a1a471a371a051)) = box27686_23_gram1879_run0 := by decide +kernel

private theorem box27686_23_gram1879_run : box27686_23_gram1875_right.bind (run row27686Orientation.signs 21 0x7653637276536372765363729840849380735371984084a7a67587a380a387a175a182a1a471a371a051) = box27686_23_gram1879_run0 :=
  box27686_23_gram1879_run0_eq

private def box27686_23_gram1879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1879_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1879_left : Option (Grid 12) := box27686_23_gram1879_leftRows.map Grid.ofRows
private theorem box27686_23_gram1879_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1879_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1879_left := by decide +kernel

private def box27686_23_gram1879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1879_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1879_right : Option (Grid 12) := box27686_23_gram1879_rightRows.map Grid.ofRows
private theorem box27686_23_gram1879_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1879_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1879_right := by decide +kernel

private def box27686_23_gram1880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1879_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759671957186217621984061a597838273807387a184a18471a62161a58193a653765363529840974084939783a2735273217380739843914390436372847140313270984084a743a787a381939143a371537143717031))).map Grid.toRows)
private def box27686_23_gram1880_run0 : Option (Grid 12) := box27686_23_gram1880_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1880_run0_eq : (box27686_23_gram1879_left.bind (run row27686Orientation.signs 32 0x862186b996b898b6967561759671957186217621984061a597838273807387a184a18471a62161a58193a653765363529840974084939783a2735273217380739843914390436372847140313270984084a743a787a381939143a371537143717031)) = box27686_23_gram1880_run0 := by decide +kernel

private def box27686_23_gram1880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1880_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b6967561759671957186217621984061a597838273807387a184a1))).map Grid.toRows)
private def box27686_23_gram1880_run32 : Option (Grid 12) := box27686_23_gram1880_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1880_run32_eq : (box27686_23_gram1880_run0.bind (run row27686Orientation.signs 17 0x862186b996b898b6967561759671957186217621984061a597838273807387a184a1)) = box27686_23_gram1880_run32 := by decide +kernel

private theorem box27686_23_gram1880_run : box27686_23_gram1879_left.bind (run row27686Orientation.signs 49 0x862186b996b898b6967561759671957186217621984061a597838273807387a184a18471a62161a58193a653765363529840974084939783a2735273217380739843914390436372847140313270984084a743a787a381939143a371537143717031) = box27686_23_gram1880_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x862186b996b898b6967561759671957186217621984061a597838273807387a184a18471a62161a58193a653765363529840974084939783a2735273217380739843914390436372847140313270984084a743a787a381939143a371537143717031 box27686_23_gram1880_run0_eq (box27686_23_gram1880_run32_eq)

def box27686_23_gram1880 : Tree 12 := .close 49 0x862186b996b898b6967561759671957186217621984061a597838273807387a184a18471a62161a58193a653765363529840974084939783a2735273217380739843914390436372847140313270984084a743a787a381939143a371537143717031
private theorem box27686_23_gram1880_checked : box27686_23_gram1880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1879_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1880_run (by decide +kernel)

private def box27686_23_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1879_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186217621984096b861a576928471a6218621984061a596a392a39783a27382738073a653635287a184a19571847192a032a0a94097408493819397835273217398439143904363728471a0515031403132a03270984084a743a787a38193a073765391436372a37163715371437170313270))).map Grid.toRows)
private def box27686_23_gram1881_run0 : Option (Grid 12) := box27686_23_gram1881_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1881_run0_eq : (box27686_23_gram1879_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675967186217621984096b861a576928471a6218621984061a596a392a39783a27382738073a653635287a184a19571847192a032a0a94097408493819397835273217398439143904363728471a0515031403132a03270984084a743a787a38193a073765391436372a37163715371437170313270)) = box27686_23_gram1881_run0 := by decide +kernel

private def box27686_23_gram1881_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1881_run0.bind (run row27686Orientation.signs 30 0x86b996b898b69675967186217621984096b861a576928471a6218621984061a596a392a39783a27382738073a653635287a184a19571847192a032a0))).map Grid.toRows)
private def box27686_23_gram1881_run32 : Option (Grid 12) := box27686_23_gram1881_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1881_run32_eq : (box27686_23_gram1881_run0.bind (run row27686Orientation.signs 30 0x86b996b898b69675967186217621984096b861a576928471a6218621984061a596a392a39783a27382738073a653635287a184a19571847192a032a0)) = box27686_23_gram1881_run32 := by decide +kernel

private theorem box27686_23_gram1881_run : box27686_23_gram1879_right.bind (run row27686Orientation.signs 62 0x86b996b898b69675967186217621984096b861a576928471a6218621984061a596a392a39783a27382738073a653635287a184a19571847192a032a0a94097408493819397835273217398439143904363728471a0515031403132a03270984084a743a787a38193a073765391436372a37163715371437170313270) = box27686_23_gram1881_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x86b996b898b69675967186217621984096b861a576928471a6218621984061a596a392a39783a27382738073a653635287a184a19571847192a032a0a94097408493819397835273217398439143904363728471a0515031403132a03270984084a743a787a38193a073765391436372a37163715371437170313270 box27686_23_gram1881_run0_eq (box27686_23_gram1881_run32_eq)

def box27686_23_gram1881 : Tree 12 := .close 62 0x86b996b898b69675967186217621984096b861a576928471a6218621984061a596a392a39783a27382738073a653635287a184a19571847192a032a0a94097408493819397835273217398439143904363728471a0515031403132a03270984084a743a787a38193a073765391436372a37163715371437170313270
private theorem box27686_23_gram1881_checked : box27686_23_gram1881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1879_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1881_run (by decide +kernel)

def box27686_23_gram1879 : Tree 12 := .split 21 0x7653637276536372765363729840849380735371984084a7a67587a380a387a175a182a1a471a371a051 3 7 (72105086089915) box27686_23_gram1880 box27686_23_gram1881
private theorem box27686_23_gram1879_checked : box27686_23_gram1879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1875_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1879_run box27686_23_gram1879_left_eq box27686_23_gram1879_right_eq box27686_23_gram1880_checked box27686_23_gram1881_checked

def box27686_23_gram1875 : Tree 12 := .split 6 0x40315073914375a143717031 1 10 (128517674419536) box27686_23_gram1876 box27686_23_gram1879
private theorem box27686_23_gram1875_checked : box27686_23_gram1875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1874_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1875_run box27686_23_gram1875_left_eq box27686_23_gram1875_right_eq box27686_23_gram1876_checked box27686_23_gram1879_checked

private def box27686_23_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1874_right.bind (run row27686Orientation.signs 3 0xa07243717031))).map Grid.toRows)
private def box27686_23_gram1882_run0 : Option (Grid 12) := box27686_23_gram1882_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1882_run0_eq : (box27686_23_gram1874_right.bind (run row27686Orientation.signs 3 0xa07243717031)) = box27686_23_gram1882_run0 := by decide +kernel

private theorem box27686_23_gram1882_run : box27686_23_gram1874_right.bind (run row27686Orientation.signs 3 0xa07243717031) = box27686_23_gram1882_run0 :=
  box27686_23_gram1882_run0_eq

private def box27686_23_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1882_run0 0 0 1 10 (128517674419536) false).map Grid.toRows)
private def box27686_23_gram1882_left : Option (Grid 12) := box27686_23_gram1882_leftRows.map Grid.ofRows
private theorem box27686_23_gram1882_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1882_run0 0 0 1 10 (128517674419536) false = box27686_23_gram1882_left := by decide +kernel

private def box27686_23_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1882_run0 0 0 1 10 (128517674419536) true).map Grid.toRows)
private def box27686_23_gram1882_right : Option (Grid 12) := box27686_23_gram1882_rightRows.map Grid.ofRows
private theorem box27686_23_gram1882_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1882_run0 0 0 1 10 (128517674419536) true = box27686_23_gram1882_right := by decide +kernel

private def box27686_23_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1882_left.bind (run row27686Orientation.signs 22 0x847184a080737653637287a181939840849384a0984080739143403184a743a787a3a07387a175a1a471a371))).map Grid.toRows)
private def box27686_23_gram1883_run0 : Option (Grid 12) := box27686_23_gram1883_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1883_run0_eq : (box27686_23_gram1882_left.bind (run row27686Orientation.signs 22 0x847184a080737653637287a181939840849384a0984080739143403184a743a787a3a07387a175a1a471a371)) = box27686_23_gram1883_run0 := by decide +kernel

private theorem box27686_23_gram1883_run : box27686_23_gram1882_left.bind (run row27686Orientation.signs 22 0x847184a080737653637287a181939840849384a0984080739143403184a743a787a3a07387a175a1a471a371) = box27686_23_gram1883_run0 :=
  box27686_23_gram1883_run0_eq

private def box27686_23_gram1883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1883_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1883_left : Option (Grid 12) := box27686_23_gram1883_leftRows.map Grid.ofRows
private theorem box27686_23_gram1883_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1883_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1883_left := by decide +kernel

private def box27686_23_gram1883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1883_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1883_right : Option (Grid 12) := box27686_23_gram1883_rightRows.map Grid.ofRows
private theorem box27686_23_gram1883_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1883_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1883_right := by decide +kernel

private def box27686_23_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1883_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a597838273807376a287a184719731a6218621984061a584938193a273827321738073a65391436352847140313270984043a787a3527390436372a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1884_run0 : Option (Grid 12) := box27686_23_gram1884_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1884_run0_eq : (box27686_23_gram1883_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b66375967186217621984096b861a597838273807376a287a184719731a6218621984061a584938193a273827321738073a65391436352847140313270984043a787a3527390436372a3715371437170313270)) = box27686_23_gram1884_run0 := by decide +kernel

private def box27686_23_gram1884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1884_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b66375967186217621984096b861a597838273))).map Grid.toRows)
private def box27686_23_gram1884_run32 : Option (Grid 12) := box27686_23_gram1884_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1884_run32_eq : (box27686_23_gram1884_run0.bind (run row27686Orientation.signs 13 0x63b996b8b39898b66375967186217621984096b861a597838273)) = box27686_23_gram1884_run32 := by decide +kernel

private theorem box27686_23_gram1884_run : box27686_23_gram1883_left.bind (run row27686Orientation.signs 45 0x63b996b8b39898b66375967186217621984096b861a597838273807376a287a184719731a6218621984061a584938193a273827321738073a65391436352847140313270984043a787a3527390436372a3715371437170313270) = box27686_23_gram1884_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x63b996b8b39898b66375967186217621984096b861a597838273807376a287a184719731a6218621984061a584938193a273827321738073a65391436352847140313270984043a787a3527390436372a3715371437170313270 box27686_23_gram1884_run0_eq (box27686_23_gram1884_run32_eq)

def box27686_23_gram1884 : Tree 12 := .close 45 0x63b996b8b39898b66375967186217621984096b861a597838273807376a287a184719731a6218621984061a584938193a273827321738073a65391436352847140313270984043a787a3527390436372a3715371437170313270
private theorem box27686_23_gram1884_checked : box27686_23_gram1884.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1883_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1884_run (by decide +kernel)

private def box27686_23_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1883_right.bind (run row27686Orientation.signs 32 0x862186b996b898b696756175967186217621984096b861a595718471a6218621984061a5978382738073a6537653635287a1847197318193a2735273217391439043637240313270984043a7a37153717031))).map Grid.toRows)
private def box27686_23_gram1885_run0 : Option (Grid 12) := box27686_23_gram1885_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1885_run0_eq : (box27686_23_gram1883_right.bind (run row27686Orientation.signs 32 0x862186b996b898b696756175967186217621984096b861a595718471a6218621984061a5978382738073a6537653635287a1847197318193a2735273217391439043637240313270984043a7a37153717031)) = box27686_23_gram1885_run0 := by decide +kernel

private def box27686_23_gram1885_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1885_run0.bind (run row27686Orientation.signs 9 0x862186b996b898b696756175967186217621))).map Grid.toRows)
private def box27686_23_gram1885_run32 : Option (Grid 12) := box27686_23_gram1885_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1885_run32_eq : (box27686_23_gram1885_run0.bind (run row27686Orientation.signs 9 0x862186b996b898b696756175967186217621)) = box27686_23_gram1885_run32 := by decide +kernel

private theorem box27686_23_gram1885_run : box27686_23_gram1883_right.bind (run row27686Orientation.signs 41 0x862186b996b898b696756175967186217621984096b861a595718471a6218621984061a5978382738073a6537653635287a1847197318193a2735273217391439043637240313270984043a7a37153717031) = box27686_23_gram1885_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x862186b996b898b696756175967186217621984096b861a595718471a6218621984061a5978382738073a6537653635287a1847197318193a2735273217391439043637240313270984043a7a37153717031 box27686_23_gram1885_run0_eq (box27686_23_gram1885_run32_eq)

def box27686_23_gram1885 : Tree 12 := .close 41 0x862186b996b898b696756175967186217621984096b861a595718471a6218621984061a5978382738073a6537653635287a1847197318193a2735273217391439043637240313270984043a7a37153717031
private theorem box27686_23_gram1885_checked : box27686_23_gram1885.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1883_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1885_run (by decide +kernel)

def box27686_23_gram1883 : Tree 12 := .split 22 0x847184a080737653637287a181939840849384a0984080739143403184a743a787a3a07387a175a1a471a371 3 7 (72105086089915) box27686_23_gram1884 box27686_23_gram1885
private theorem box27686_23_gram1883_checked : box27686_23_gram1883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1882_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1883_run box27686_23_gram1883_left_eq box27686_23_gram1883_right_eq box27686_23_gram1884_checked box27686_23_gram1885_checked

private def box27686_23_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1882_right.bind (run row27686Orientation.signs 6 0x76a2a273507375a1a471a371))).map Grid.toRows)
private def box27686_23_gram1886_run0 : Option (Grid 12) := box27686_23_gram1886_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1886_run0_eq : (box27686_23_gram1882_right.bind (run row27686Orientation.signs 6 0x76a2a273507375a1a471a371)) = box27686_23_gram1886_run0 := by decide +kernel

private theorem box27686_23_gram1886_run : box27686_23_gram1882_right.bind (run row27686Orientation.signs 6 0x76a2a273507375a1a471a371) = box27686_23_gram1886_run0 :=
  box27686_23_gram1886_run0_eq

private def box27686_23_gram1886_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1886_run0 0 0 3 7 (72105086089915) false).map Grid.toRows)
private def box27686_23_gram1886_left : Option (Grid 12) := box27686_23_gram1886_leftRows.map Grid.ofRows
private theorem box27686_23_gram1886_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1886_run0 0 0 3 7 (72105086089915) false = box27686_23_gram1886_left := by decide +kernel

private def box27686_23_gram1886_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1886_run0 0 0 3 7 (72105086089915) true).map Grid.toRows)
private def box27686_23_gram1886_right : Option (Grid 12) := box27686_23_gram1886_rightRows.map Grid.ofRows
private theorem box27686_23_gram1886_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1886_run0 0 0 3 7 (72105086089915) true = box27686_23_gram1886_right := by decide +kernel

private def box27686_23_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1886_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b9967561758493819382a1967195719731762198a084a0a94061a58493827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270))).map Grid.toRows)
private def box27686_23_gram1887_run0 : Option (Grid 12) := box27686_23_gram1887_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1887_run0_eq : (box27686_23_gram1886_left.bind (run row27686Orientation.signs 32 0x96b898b6967186217621984086b9967561758493819382a1967195719731762198a084a0a94061a58493827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270)) = box27686_23_gram1887_run0 := by decide +kernel

private def box27686_23_gram1887_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1887_run0.bind (run row27686Orientation.signs 11 0x96b898b6967186217621984086b99675617584938193))).map Grid.toRows)
private def box27686_23_gram1887_run32 : Option (Grid 12) := box27686_23_gram1887_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1887_run32_eq : (box27686_23_gram1887_run0.bind (run row27686Orientation.signs 11 0x96b898b6967186217621984086b99675617584938193)) = box27686_23_gram1887_run32 := by decide +kernel

private theorem box27686_23_gram1887_run : box27686_23_gram1886_left.bind (run row27686Orientation.signs 43 0x96b898b6967186217621984086b9967561758493819382a1967195719731762198a084a0a94061a58493827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270) = box27686_23_gram1887_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x96b898b6967186217621984086b9967561758493819382a1967195719731762198a084a0a94061a58493827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270 box27686_23_gram1887_run0_eq (box27686_23_gram1887_run32_eq)

def box27686_23_gram1887 : Tree 12 := .close 43 0x96b898b6967186217621984086b9967561758493819382a1967195719731762198a084a0a94061a58493827321738073a6537653914390436352a05150314031327043a787a352736372a072a3715371437170313270
private theorem box27686_23_gram1887_checked : box27686_23_gram1887.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1886_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1887_run (by decide +kernel)

private def box27686_23_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1886_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b86175827387a19671847186217621984061a58493819398439731a62198a084a0a94061a58493a273827321738073a653765391436352a05150314031327043a787a352736372a072a371537170313270))).map Grid.toRows)
private def box27686_23_gram1888_run0 : Option (Grid 12) := box27686_23_gram1888_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1888_run0_eq : (box27686_23_gram1886_right.bind (run row27686Orientation.signs 32 0x98b6967186217621984086b996b86175827387a19671847186217621984061a58493819398439731a62198a084a0a94061a58493a273827321738073a653765391436352a05150314031327043a787a352736372a072a371537170313270)) = box27686_23_gram1888_run0 := by decide +kernel

private def box27686_23_gram1888_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1888_run0.bind (run row27686Orientation.signs 15 0x98b6967186217621984086b996b86175827387a196718471862176219840))).map Grid.toRows)
private def box27686_23_gram1888_run32 : Option (Grid 12) := box27686_23_gram1888_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1888_run32_eq : (box27686_23_gram1888_run0.bind (run row27686Orientation.signs 15 0x98b6967186217621984086b996b86175827387a196718471862176219840)) = box27686_23_gram1888_run32 := by decide +kernel

private theorem box27686_23_gram1888_run : box27686_23_gram1886_right.bind (run row27686Orientation.signs 47 0x98b6967186217621984086b996b86175827387a19671847186217621984061a58493819398439731a62198a084a0a94061a58493a273827321738073a653765391436352a05150314031327043a787a352736372a072a371537170313270) = box27686_23_gram1888_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b6967186217621984086b996b86175827387a19671847186217621984061a58493819398439731a62198a084a0a94061a58493a273827321738073a653765391436352a05150314031327043a787a352736372a072a371537170313270 box27686_23_gram1888_run0_eq (box27686_23_gram1888_run32_eq)

def box27686_23_gram1888 : Tree 12 := .close 47 0x98b6967186217621984086b996b86175827387a19671847186217621984061a58493819398439731a62198a084a0a94061a58493a273827321738073a653765391436352a05150314031327043a787a352736372a072a371537170313270
private theorem box27686_23_gram1888_checked : box27686_23_gram1888.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1886_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1888_run (by decide +kernel)

def box27686_23_gram1886 : Tree 12 := .split 6 0x76a2a273507375a1a471a371 3 7 (72105086089915) box27686_23_gram1887 box27686_23_gram1888
private theorem box27686_23_gram1886_checked : box27686_23_gram1886.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1882_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1886_run box27686_23_gram1886_left_eq box27686_23_gram1886_right_eq box27686_23_gram1887_checked box27686_23_gram1888_checked

def box27686_23_gram1882 : Tree 12 := .split 3 0xa07243717031 1 10 (128517674419536) box27686_23_gram1883 box27686_23_gram1886
private theorem box27686_23_gram1882_checked : box27686_23_gram1882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1874_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1882_run box27686_23_gram1882_left_eq box27686_23_gram1882_right_eq box27686_23_gram1883_checked box27686_23_gram1886_checked

def box27686_23_gram1874 : Tree 12 := .split 5 0x9230327043a7a3717031 1 7 (-60200440474821) box27686_23_gram1875 box27686_23_gram1882
theorem box27686_23_gram1874_checked : box27686_23_gram1874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1873_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1874_run box27686_23_gram1874_left_eq box27686_23_gram1874_right_eq box27686_23_gram1875_checked box27686_23_gram1882_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
