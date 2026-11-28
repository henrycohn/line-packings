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
private def box27686_3_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram766_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371))).map Grid.toRows)
private def box27686_3_gram767_run0 : Option (Grid 12) := box27686_3_gram767_run0Rows.map Grid.ofRows
private theorem box27686_3_gram767_run0_eq : (box27686_3_gram766_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371)) = box27686_3_gram767_run0 := by decide +kernel

private theorem box27686_3_gram767_run : box27686_3_gram766_left.bind (run row27686Orientation.signs 4 0xa94143a7a471a371) = box27686_3_gram767_run0 :=
  box27686_3_gram767_run0_eq

private def box27686_3_gram767_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram767_run0 0 0 3 7 (71240777592911) false).map Grid.toRows)
private def box27686_3_gram767_left : Option (Grid 12) := box27686_3_gram767_leftRows.map Grid.ofRows
private theorem box27686_3_gram767_left_eq : splitChild? row27686Orientation.signs box27686_3_gram767_run0 0 0 3 7 (71240777592911) false = box27686_3_gram767_left := by decide +kernel

private def box27686_3_gram767_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram767_run0 0 0 3 7 (71240777592911) true).map Grid.toRows)
private def box27686_3_gram767_right : Option (Grid 12) := box27686_3_gram767_rightRows.map Grid.ofRows
private theorem box27686_3_gram767_right_eq : splitChild? row27686Orientation.signs box27686_3_gram767_run0 0 0 3 7 (71240777592911) true = box27686_3_gram767_right := by decide +kernel

private theorem box27686_3_gram768_run : box27686_3_gram767_left.bind (run row27686Orientation.signs 0 0x0) = box27686_3_gram767_left :=
  run_from_zero row27686Orientation.signs 0 box27686_3_gram767_left

private def box27686_3_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram767_left 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram768_left : Option (Grid 12) := box27686_3_gram768_leftRows.map Grid.ofRows
private theorem box27686_3_gram768_left_eq : splitChild? row27686Orientation.signs box27686_3_gram767_left 0 0 1 7 (-50712489381561) false = box27686_3_gram768_left := by decide +kernel

private def box27686_3_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram767_left 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram768_right : Option (Grid 12) := box27686_3_gram768_rightRows.map Grid.ofRows
private theorem box27686_3_gram768_right_eq : splitChild? row27686Orientation.signs box27686_3_gram767_left 0 0 1 7 (-50712489381561) true = box27686_3_gram768_right := by decide +kernel

private def box27686_3_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram768_left.bind (run row27686Orientation.signs 32 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7917481939783807387a1874198408193847198a084a0a94091408493a9835273217380739871537197314031327087a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram769_run0 : Option (Grid 12) := box27686_3_gram769_run0Rows.map Grid.ofRows
private theorem box27686_3_gram769_run0_eq : (box27686_3_gram768_left.bind (run row27686Orientation.signs 32 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7917481939783807387a1874198408193847198a084a0a94091408493a9835273217380739871537197314031327087a3a0739143a07275a1a471a37143717031)) = box27686_3_gram769_run0 := by decide +kernel

private def box27686_3_gram769_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram769_run0.bind (run row27686Orientation.signs 32 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7))).map Grid.toRows)
private def box27686_3_gram769_run32 : Option (Grid 12) := box27686_3_gram769_run32Rows.map Grid.ofRows
private theorem box27686_3_gram769_run32_eq : (box27686_3_gram769_run0.bind (run row27686Orientation.signs 32 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7)) = box27686_3_gram769_run32 := by decide +kernel

private def box27686_3_gram769_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram769_run32.bind (run row27686Orientation.signs 12 0xb573b562b781b28187418490b398b19882a752b6b1849174))).map Grid.toRows)
private def box27686_3_gram769_run64 : Option (Grid 12) := box27686_3_gram769_run64Rows.map Grid.ofRows
private theorem box27686_3_gram769_run64_eq : (box27686_3_gram769_run32.bind (run row27686Orientation.signs 12 0xb573b562b781b28187418490b398b19882a752b6b1849174)) = box27686_3_gram769_run64 := by decide +kernel

private theorem box27686_3_gram769_run : box27686_3_gram768_left.bind (run row27686Orientation.signs 76 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7917481939783807387a1874198408193847198a084a0a94091408493a9835273217380739871537197314031327087a3a0739143a07275a1a471a37143717031) = box27686_3_gram769_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7917481939783807387a1874198408193847198a084a0a94091408493a9835273217380739871537197314031327087a3a0739143a07275a1a471a37143717031 box27686_3_gram769_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7 box27686_3_gram769_run32_eq (box27686_3_gram769_run64_eq))

def box27686_3_gram769 : Tree 12 := .close 76 0xb573b562b781b28187418490b398b19882a752b6b1849174b2a381939783b573a27382739173807387a18091b7818741903184909840b39884a7a3879174b793b193819397839173807387a1a481874190319840b39884a7917481939783807387a1874198408193847198a084a0a94091408493a9835273217380739871537197314031327087a3a0739143a07275a1a471a37143717031
private theorem box27686_3_gram769_checked : box27686_3_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram768_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram769_run (by decide +kernel)

private def box27686_3_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram768_right.bind (run row27686Orientation.signs 32 0x98b6967186717621984086b996b861a5807387a19671a621862161a58193a621984061a584939783a2732173a6537653635284a098409140632032108273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram770_run0 : Option (Grid 12) := box27686_3_gram770_run0Rows.map Grid.ofRows
private theorem box27686_3_gram770_run0_eq : (box27686_3_gram768_right.bind (run row27686Orientation.signs 32 0x98b6967186717621984086b996b861a5807387a19671a621862161a58193a621984061a584939783a2732173a6537653635284a098409140632032108273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031)) = box27686_3_gram770_run0 := by decide +kernel

private def box27686_3_gram770_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram770_run0.bind (run row27686Orientation.signs 18 0x98b6967186717621984086b996b861a5807387a19671a621862161a58193a621984061a5))).map Grid.toRows)
private def box27686_3_gram770_run32 : Option (Grid 12) := box27686_3_gram770_run32Rows.map Grid.ofRows
private theorem box27686_3_gram770_run32_eq : (box27686_3_gram770_run0.bind (run row27686Orientation.signs 18 0x98b6967186717621984086b996b861a5807387a19671a621862161a58193a621984061a5)) = box27686_3_gram770_run32 := by decide +kernel

private theorem box27686_3_gram770_run : box27686_3_gram768_right.bind (run row27686Orientation.signs 50 0x98b6967186717621984086b996b861a5807387a19671a621862161a58193a621984061a584939783a2732173a6537653635284a098409140632032108273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031) = box27686_3_gram770_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b6967186717621984086b996b861a5807387a19671a621862161a58193a621984061a584939783a2732173a6537653635284a098409140632032108273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031 box27686_3_gram770_run0_eq (box27686_3_gram770_run32_eq)

def box27686_3_gram770 : Tree 12 := .close 50 0x98b6967186717621984086b996b861a5807387a19671a621862161a58193a621984061a584939783a2732173a6537653635284a098409140632032108273527321738073537197314031327084a787a3a0739143a072607287a175a1a471a37143717031
private theorem box27686_3_gram770_checked : box27686_3_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram768_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram770_run (by decide +kernel)

def box27686_3_gram768 : Tree 12 := .split 0 0x0 1 7 (-50712489381561) box27686_3_gram769 box27686_3_gram770
private theorem box27686_3_gram768_checked : box27686_3_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram767_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram768_run box27686_3_gram768_left_eq box27686_3_gram768_right_eq box27686_3_gram769_checked box27686_3_gram770_checked

private def box27686_3_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram767_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_3_gram771_run0 : Option (Grid 12) := box27686_3_gram771_run0Rows.map Grid.ofRows
private theorem box27686_3_gram771_run0_eq : (box27686_3_gram767_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_3_gram771_run0 := by decide +kernel

private theorem box27686_3_gram771_run : box27686_3_gram767_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_3_gram771_run0 :=
  box27686_3_gram771_run0_eq

private def box27686_3_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram771_run0 0 0 1 7 (-50712489381561) false).map Grid.toRows)
private def box27686_3_gram771_left : Option (Grid 12) := box27686_3_gram771_leftRows.map Grid.ofRows
private theorem box27686_3_gram771_left_eq : splitChild? row27686Orientation.signs box27686_3_gram771_run0 0 0 1 7 (-50712489381561) false = box27686_3_gram771_left := by decide +kernel

private def box27686_3_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram771_run0 0 0 1 7 (-50712489381561) true).map Grid.toRows)
private def box27686_3_gram771_right : Option (Grid 12) := box27686_3_gram771_rightRows.map Grid.ofRows
private theorem box27686_3_gram771_right_eq : splitChild? row27686Orientation.signs box27686_3_gram771_run0 0 0 1 7 (-50712489381561) true = box27686_3_gram771_right := by decide +kernel

private def box27686_3_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram771_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b184b793b1939840b39884a791749783807387a1874198408193984384a09140849352738073403198a03270a940981087a380a3a0739143a07275a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram772_run0 : Option (Grid 12) := box27686_3_gram772_run0Rows.map Grid.ofRows
private theorem box27686_3_gram772_run0_eq : (box27686_3_gram771_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b781b398b198b184b793b1939840b39884a791749783807387a1874198408193984384a09140849352738073403198a03270a940981087a380a3a0739143a07275a1a471a37143717031)) = box27686_3_gram772_run0 := by decide +kernel

private def box27686_3_gram772_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram772_run0.bind (run row27686Orientation.signs 9 0x52b6b573b273b753b781b398b198b184b793))).map Grid.toRows)
private def box27686_3_gram772_run32 : Option (Grid 12) := box27686_3_gram772_run32Rows.map Grid.ofRows
private theorem box27686_3_gram772_run32_eq : (box27686_3_gram772_run0.bind (run row27686Orientation.signs 9 0x52b6b573b273b753b781b398b198b184b793)) = box27686_3_gram772_run32 := by decide +kernel

private theorem box27686_3_gram772_run : box27686_3_gram771_left.bind (run row27686Orientation.signs 41 0x52b6b573b273b753b781b398b198b184b793b1939840b39884a791749783807387a1874198408193984384a09140849352738073403198a03270a940981087a380a3a0739143a07275a1a471a37143717031) = box27686_3_gram772_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b573b273b753b781b398b198b184b793b1939840b39884a791749783807387a1874198408193984384a09140849352738073403198a03270a940981087a380a3a0739143a07275a1a471a37143717031 box27686_3_gram772_run0_eq (box27686_3_gram772_run32_eq)

def box27686_3_gram772 : Tree 12 := .close 41 0x52b6b573b273b753b781b398b198b184b793b1939840b39884a791749783807387a1874198408193984384a09140849352738073403198a03270a940981087a380a3a0739143a07275a1a471a37143717031
private theorem box27686_3_gram772_checked : box27686_3_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram771_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram772_run (by decide +kernel)

private def box27686_3_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram771_right.bind (run row27686Orientation.signs 23 0x81939840849398a084a0a94063202173807353714031327084a787a3a0739143a072607275a1a471a37143717031))).map Grid.toRows)
private def box27686_3_gram773_run0 : Option (Grid 12) := box27686_3_gram773_run0Rows.map Grid.ofRows
private theorem box27686_3_gram773_run0_eq : (box27686_3_gram771_right.bind (run row27686Orientation.signs 23 0x81939840849398a084a0a94063202173807353714031327084a787a3a0739143a072607275a1a471a37143717031)) = box27686_3_gram773_run0 := by decide +kernel

private theorem box27686_3_gram773_run : box27686_3_gram771_right.bind (run row27686Orientation.signs 23 0x81939840849398a084a0a94063202173807353714031327084a787a3a0739143a072607275a1a471a37143717031) = box27686_3_gram773_run0 :=
  box27686_3_gram773_run0_eq

private def box27686_3_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram773_run0 0 0 1 10 (121703688875783) false).map Grid.toRows)
private def box27686_3_gram773_left : Option (Grid 12) := box27686_3_gram773_leftRows.map Grid.ofRows
private theorem box27686_3_gram773_left_eq : splitChild? row27686Orientation.signs box27686_3_gram773_run0 0 0 1 10 (121703688875783) false = box27686_3_gram773_left := by decide +kernel

private def box27686_3_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_3_gram773_run0 0 0 1 10 (121703688875783) true).map Grid.toRows)
private def box27686_3_gram773_right : Option (Grid 12) := box27686_3_gram773_rightRows.map Grid.ofRows
private theorem box27686_3_gram773_right_eq : splitChild? row27686Orientation.signs box27686_3_gram773_run0 0 0 1 10 (121703688875783) true = box27686_3_gram773_right := by decide +kernel

private def box27686_3_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram773_left.bind (run row27686Orientation.signs 32 0x80738072706287a1768160818261862186b996b882a786a561a5819385739173a65396726352857153718741973192a098409174a9839783a27382735273807387a175a184a1a471a371))).map Grid.toRows)
private def box27686_3_gram774_run0 : Option (Grid 12) := box27686_3_gram774_run0Rows.map Grid.ofRows
private theorem box27686_3_gram774_run0_eq : (box27686_3_gram773_left.bind (run row27686Orientation.signs 32 0x80738072706287a1768160818261862186b996b882a786a561a5819385739173a65396726352857153718741973192a098409174a9839783a27382735273807387a175a184a1a471a371)) = box27686_3_gram774_run0 := by decide +kernel

private def box27686_3_gram774_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram774_run0.bind (run row27686Orientation.signs 5 0x80738072706287a17681))).map Grid.toRows)
private def box27686_3_gram774_run32 : Option (Grid 12) := box27686_3_gram774_run32Rows.map Grid.ofRows
private theorem box27686_3_gram774_run32_eq : (box27686_3_gram774_run0.bind (run row27686Orientation.signs 5 0x80738072706287a17681)) = box27686_3_gram774_run32 := by decide +kernel

private theorem box27686_3_gram774_run : box27686_3_gram773_left.bind (run row27686Orientation.signs 37 0x80738072706287a1768160818261862186b996b882a786a561a5819385739173a65396726352857153718741973192a098409174a9839783a27382735273807387a175a184a1a471a371) = box27686_3_gram774_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x80738072706287a1768160818261862186b996b882a786a561a5819385739173a65396726352857153718741973192a098409174a9839783a27382735273807387a175a184a1a471a371 box27686_3_gram774_run0_eq (box27686_3_gram774_run32_eq)

def box27686_3_gram774 : Tree 12 := .close 37 0x80738072706287a1768160818261862186b996b882a786a561a5819385739173a65396726352857153718741973192a098409174a9839783a27382735273807387a175a184a1a471a371
private theorem box27686_3_gram774_checked : box27686_3_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram773_left = true :=
  Tree.checkToFrom_close_eq box27686_3_gram774_run (by decide +kernel)

private def box27686_3_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram773_right.bind (run row27686Orientation.signs 32 0x64a0a690649096806480961086b961a960a996b864a561a5a685917497838573807387a196718571a051874197315031a6218621a940984061a584938193a273827321735073a65391439043769296726352847153719731403192a032a043a7a9839783a2735273a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_3_gram775_run0 : Option (Grid 12) := box27686_3_gram775_run0Rows.map Grid.ofRows
private theorem box27686_3_gram775_run0_eq : (box27686_3_gram773_right.bind (run row27686Orientation.signs 32 0x64a0a690649096806480961086b961a960a996b864a561a5a685917497838573807387a196718571a051874197315031a6218621a940984061a584938193a273827321735073a65391439043769296726352847153719731403192a032a043a7a9839783a2735273a073807387a175a1a471a371)) = box27686_3_gram775_run0 := by decide +kernel

private def box27686_3_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_3_gram775_run0.bind (run row27686Orientation.signs 26 0x64a0a690649096806480961086b961a960a996b864a561a5a685917497838573807387a196718571a051874197315031a6218621))).map Grid.toRows)
private def box27686_3_gram775_run32 : Option (Grid 12) := box27686_3_gram775_run32Rows.map Grid.ofRows
private theorem box27686_3_gram775_run32_eq : (box27686_3_gram775_run0.bind (run row27686Orientation.signs 26 0x64a0a690649096806480961086b961a960a996b864a561a5a685917497838573807387a196718571a051874197315031a6218621)) = box27686_3_gram775_run32 := by decide +kernel

private theorem box27686_3_gram775_run : box27686_3_gram773_right.bind (run row27686Orientation.signs 58 0x64a0a690649096806480961086b961a960a996b864a561a5a685917497838573807387a196718571a051874197315031a6218621a940984061a584938193a273827321735073a65391439043769296726352847153719731403192a032a043a7a9839783a2735273a073807387a175a1a471a371) = box27686_3_gram775_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x64a0a690649096806480961086b961a960a996b864a561a5a685917497838573807387a196718571a051874197315031a6218621a940984061a584938193a273827321735073a65391439043769296726352847153719731403192a032a043a7a9839783a2735273a073807387a175a1a471a371 box27686_3_gram775_run0_eq (box27686_3_gram775_run32_eq)

def box27686_3_gram775 : Tree 12 := .close 58 0x64a0a690649096806480961086b961a960a996b864a561a5a685917497838573807387a196718571a051874197315031a6218621a940984061a584938193a273827321735073a65391439043769296726352847153719731403192a032a043a7a9839783a2735273a073807387a175a1a471a371
private theorem box27686_3_gram775_checked : box27686_3_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram773_right = true :=
  Tree.checkToFrom_close_eq box27686_3_gram775_run (by decide +kernel)

def box27686_3_gram773 : Tree 12 := .split 23 0x81939840849398a084a0a94063202173807353714031327084a787a3a0739143a072607275a1a471a37143717031 1 10 (121703688875783) box27686_3_gram774 box27686_3_gram775
private theorem box27686_3_gram773_checked : box27686_3_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram771_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram773_run box27686_3_gram773_left_eq box27686_3_gram773_right_eq box27686_3_gram774_checked box27686_3_gram775_checked

def box27686_3_gram771 : Tree 12 := .split 1 0x9230 1 7 (-50712489381561) box27686_3_gram772 box27686_3_gram773
private theorem box27686_3_gram771_checked : box27686_3_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram767_right = true :=
  Tree.checkToFrom_split_eq box27686_3_gram771_run box27686_3_gram771_left_eq box27686_3_gram771_right_eq box27686_3_gram772_checked box27686_3_gram773_checked

def box27686_3_gram767 : Tree 12 := .split 4 0xa94143a7a471a371 3 7 (71240777592911) box27686_3_gram768 box27686_3_gram771
theorem box27686_3_gram767_checked : box27686_3_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_3_gram766_left = true :=
  Tree.checkToFrom_split_eq box27686_3_gram767_run box27686_3_gram767_left_eq box27686_3_gram767_right_eq box27686_3_gram768_checked box27686_3_gram771_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
