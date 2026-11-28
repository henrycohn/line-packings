module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box17.Bounds

/-! # Gram checks for row 27686 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_17_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram849_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_17_gram850_run0 : Option (Grid 12) := box27686_17_gram850_run0Rows.map Grid.ofRows
private theorem box27686_17_gram850_run0_eq : (box27686_17_gram849_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_17_gram850_run0 := by decide +kernel

private theorem box27686_17_gram850_run : box27686_17_gram849_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_17_gram850_run0 :=
  box27686_17_gram850_run0_eq

private def box27686_17_gram850_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram850_run0 0 0 1 10 (91901038730146) false).map Grid.toRows)
private def box27686_17_gram850_left : Option (Grid 12) := box27686_17_gram850_leftRows.map Grid.ofRows
private theorem box27686_17_gram850_left_eq : splitChild? row27686Orientation.signs box27686_17_gram850_run0 0 0 1 10 (91901038730146) false = box27686_17_gram850_left := by decide +kernel

private def box27686_17_gram850_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram850_run0 0 0 1 10 (91901038730146) true).map Grid.toRows)
private def box27686_17_gram850_right : Option (Grid 12) := box27686_17_gram850_rightRows.map Grid.ofRows
private theorem box27686_17_gram850_right_eq : splitChild? row27686Orientation.signs box27686_17_gram850_run0 0 0 1 10 (91901038730146) true = box27686_17_gram850_right := by decide +kernel

private def box27686_17_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram850_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819391738173807387a140819871847197318731903191748193978384739173807387a1987143718490981084a79174819397839173807387a143919871973190319174819397839173987197319174978391809830807387a1a471))).map Grid.toRows)
private def box27686_17_gram851_run0 : Option (Grid 12) := box27686_17_gram851_run0Rows.map Grid.ofRows
private theorem box27686_17_gram851_run0_eq : (box27686_17_gram850_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819391738173807387a140819871847197318731903191748193978384739173807387a1987143718490981084a79174819397839173807387a143919871973190319174819397839173987197319174978391809830807387a1a471)) = box27686_17_gram851_run0 := by decide +kernel

private def box27686_17_gram851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram851_run0.bind (run row27686Orientation.signs 19 0x8174817387a184909840819391738173807387a1408198718471973187319031917481939783))).map Grid.toRows)
private def box27686_17_gram851_run32 : Option (Grid 12) := box27686_17_gram851_run32Rows.map Grid.ofRows
private theorem box27686_17_gram851_run32_eq : (box27686_17_gram851_run0.bind (run row27686Orientation.signs 19 0x8174817387a184909840819391738173807387a1408198718471973187319031917481939783)) = box27686_17_gram851_run32 := by decide +kernel

private theorem box27686_17_gram851_run : box27686_17_gram850_left.bind (run row27686Orientation.signs 51 0x8174817387a184909840819391738173807387a140819871847197318731903191748193978384739173807387a1987143718490981084a79174819397839173807387a143919871973190319174819397839173987197319174978391809830807387a1a471) = box27686_17_gram851_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x8174817387a184909840819391738173807387a140819871847197318731903191748193978384739173807387a1987143718490981084a79174819397839173807387a143919871973190319174819397839173987197319174978391809830807387a1a471 box27686_17_gram851_run0_eq (box27686_17_gram851_run32_eq)

def box27686_17_gram851 : Tree 12 := .close 51 0x8174817387a184909840819391738173807387a140819871847197318731903191748193978384739173807387a1987143718490981084a79174819397839173807387a143919871973190319174819397839173987197319174978391809830807387a1a471
private theorem box27686_17_gram851_checked : box27686_17_gram851.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram850_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram851_run (by decide +kernel)

private def box27686_17_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram850_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371))).map Grid.toRows)
private def box27686_17_gram852_run0 : Option (Grid 12) := box27686_17_gram852_run0Rows.map Grid.ofRows
private theorem box27686_17_gram852_run0_eq : (box27686_17_gram850_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371)) = box27686_17_gram852_run0 := by decide +kernel

private theorem box27686_17_gram852_run : box27686_17_gram850_right.bind (run row27686Orientation.signs 4 0x43a775a1a471a371) = box27686_17_gram852_run0 :=
  box27686_17_gram852_run0_eq

private def box27686_17_gram852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram852_run0 0 0 3 7 (75957669076354) false).map Grid.toRows)
private def box27686_17_gram852_left : Option (Grid 12) := box27686_17_gram852_leftRows.map Grid.ofRows
private theorem box27686_17_gram852_left_eq : splitChild? row27686Orientation.signs box27686_17_gram852_run0 0 0 3 7 (75957669076354) false = box27686_17_gram852_left := by decide +kernel

private def box27686_17_gram852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram852_run0 0 0 3 7 (75957669076354) true).map Grid.toRows)
private def box27686_17_gram852_right : Option (Grid 12) := box27686_17_gram852_rightRows.map Grid.ofRows
private theorem box27686_17_gram852_right_eq : splitChild? row27686Orientation.signs box27686_17_gram852_run0 0 0 3 7 (75957669076354) true = box27686_17_gram852_right := by decide +kernel

private def box27686_17_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram852_left.bind (run row27686Orientation.signs 13 0x849098408493403198308473807387a1437143a787a3a3717031))).map Grid.toRows)
private def box27686_17_gram853_run0 : Option (Grid 12) := box27686_17_gram853_run0Rows.map Grid.ofRows
private theorem box27686_17_gram853_run0_eq : (box27686_17_gram852_left.bind (run row27686Orientation.signs 13 0x849098408493403198308473807387a1437143a787a3a3717031)) = box27686_17_gram853_run0 := by decide +kernel

private theorem box27686_17_gram853_run : box27686_17_gram852_left.bind (run row27686Orientation.signs 13 0x849098408493403198308473807387a1437143a787a3a3717031) = box27686_17_gram853_run0 :=
  box27686_17_gram853_run0_eq

private def box27686_17_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram853_run0 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram853_left : Option (Grid 12) := box27686_17_gram853_leftRows.map Grid.ofRows
private theorem box27686_17_gram853_left_eq : splitChild? row27686Orientation.signs box27686_17_gram853_run0 0 0 1 10 (103422215487222) false = box27686_17_gram853_left := by decide +kernel

private def box27686_17_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram853_run0 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram853_right : Option (Grid 12) := box27686_17_gram853_rightRows.map Grid.ofRows
private theorem box27686_17_gram853_right_eq : splitChild? row27686Orientation.signs box27686_17_gram853_run0 0 0 1 10 (103422215487222) true = box27686_17_gram853_right := by decide +kernel

private def box27686_17_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram853_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b1849174819397839173807387a184a1903184a0849098109174819397839173807387a1a081981091748193978391739840917497838473a073807387a175a1a471))).map Grid.toRows)
private def box27686_17_gram854_run0 : Option (Grid 12) := box27686_17_gram854_run0Rows.map Grid.ofRows
private theorem box27686_17_gram854_run0_eq : (box27686_17_gram853_left.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b1849174819397839173807387a184a1903184a0849098109174819397839173807387a1a081981091748193978391739840917497838473a073807387a175a1a471)) = box27686_17_gram854_run0 := by decide +kernel

private def box27686_17_gram854_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram854_run0.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b184))).map Grid.toRows)
private def box27686_17_gram854_run32 : Option (Grid 12) := box27686_17_gram854_run32Rows.map Grid.ofRows
private theorem box27686_17_gram854_run32_eq : (box27686_17_gram854_run0.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b184)) = box27686_17_gram854_run32 := by decide +kernel

private def box27686_17_gram854_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram854_run32.bind (run row27686Orientation.signs 8 0x52b6b284b573b27382735273427387a1))).map Grid.toRows)
private def box27686_17_gram854_run64 : Option (Grid 12) := box27686_17_gram854_run64Rows.map Grid.ofRows
private theorem box27686_17_gram854_run64_eq : (box27686_17_gram854_run32.bind (run row27686Orientation.signs 8 0x52b6b284b573b27382735273427387a1)) = box27686_17_gram854_run64 := by decide +kernel

private theorem box27686_17_gram854_run : box27686_17_gram853_left.bind (run row27686Orientation.signs 72 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b1849174819397839173807387a184a1903184a0849098109174819397839173807387a1a081981091748193978391739840917497838473a073807387a175a1a471) = box27686_17_gram854_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b1849174819397839173807387a184a1903184a0849098109174819397839173807387a1a081981091748193978391739840917497838473a073807387a175a1a471 box27686_17_gram854_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b184 box27686_17_gram854_run32_eq (box27686_17_gram854_run64_eq))

def box27686_17_gram854 : Tree 12 := .close 72 0x52b6b284b573b27382735273427387a1b781b481847153714371874184903270b398b19842a7b19771947094b18491748193978398739173807387a1b781a4814081874197318490b794b1947194b1849174819397839173807387a184a1903184a0849098109174819397839173807387a1a081981091748193978391739840917497838473a073807387a175a1a471
private theorem box27686_17_gram854_checked : box27686_17_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram853_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram854_run (by decide +kernel)

private def box27686_17_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram853_right.bind (run row27686Orientation.signs 9 0x984084a0a051a0738073507387a175a1a371))).map Grid.toRows)
private def box27686_17_gram855_run0 : Option (Grid 12) := box27686_17_gram855_run0Rows.map Grid.ofRows
private theorem box27686_17_gram855_run0_eq : (box27686_17_gram853_right.bind (run row27686Orientation.signs 9 0x984084a0a051a0738073507387a175a1a371)) = box27686_17_gram855_run0 := by decide +kernel

private theorem box27686_17_gram855_run : box27686_17_gram853_right.bind (run row27686Orientation.signs 9 0x984084a0a051a0738073507387a175a1a371) = box27686_17_gram855_run0 :=
  box27686_17_gram855_run0_eq

private def box27686_17_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram855_run0 0 0 1 7 (-57337508458919) false).map Grid.toRows)
private def box27686_17_gram855_left : Option (Grid 12) := box27686_17_gram855_leftRows.map Grid.ofRows
private theorem box27686_17_gram855_left_eq : splitChild? row27686Orientation.signs box27686_17_gram855_run0 0 0 1 7 (-57337508458919) false = box27686_17_gram855_left := by decide +kernel

private def box27686_17_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram855_run0 0 0 1 7 (-57337508458919) true).map Grid.toRows)
private def box27686_17_gram855_right : Option (Grid 12) := box27686_17_gram855_rightRows.map Grid.ofRows
private theorem box27686_17_gram855_right_eq : splitChild? row27686Orientation.signs box27686_17_gram855_run0 0 0 1 7 (-57337508458919) true = box27686_17_gram855_right := by decide +kernel

private def box27686_17_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram855_left.bind (run row27686Orientation.signs 25 0x409884a7a48780948073984387a184a1705187419031503181939173984384715371403184a091748493978387a1a4714371))).map Grid.toRows)
private def box27686_17_gram856_run0 : Option (Grid 12) := box27686_17_gram856_run0Rows.map Grid.ofRows
private theorem box27686_17_gram856_run0_eq : (box27686_17_gram855_left.bind (run row27686Orientation.signs 25 0x409884a7a48780948073984387a184a1705187419031503181939173984384715371403184a091748493978387a1a4714371)) = box27686_17_gram856_run0 := by decide +kernel

private theorem box27686_17_gram856_run : box27686_17_gram855_left.bind (run row27686Orientation.signs 25 0x409884a7a48780948073984387a184a1705187419031503181939173984384715371403184a091748493978387a1a4714371) = box27686_17_gram856_run0 :=
  box27686_17_gram856_run0_eq

def box27686_17_gram856 : Tree 12 := .close 25 0x409884a7a48780948073984387a184a1705187419031503181939173984384715371403184a091748493978387a1a4714371
private theorem box27686_17_gram856_checked : box27686_17_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram855_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram856_run (by decide +kernel)

private def box27686_17_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram855_right.bind (run row27686Orientation.signs 32 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031917497837653637287a1534198a38193765398436372847154715371403184a03270a94087a38493a983a07380739143a072607287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_17_gram857_run0 : Option (Grid 12) := box27686_17_gram857_run0Rows.map Grid.ofRows
private theorem box27686_17_gram857_run0_eq : (box27686_17_gram855_right.bind (run row27686Orientation.signs 32 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031917497837653637287a1534198a38193765398436372847154715371403184a03270a94087a38493a983a07380739143a072607287a175a1a471a37143717031)) = box27686_17_gram857_run0 := by decide +kernel

private def box27686_17_gram857_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram857_run0.bind (run row27686Orientation.signs 32 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031))).map Grid.toRows)
private def box27686_17_gram857_run32 : Option (Grid 12) := box27686_17_gram857_run32Rows.map Grid.ofRows
private theorem box27686_17_gram857_run32_eq : (box27686_17_gram857_run0.bind (run row27686Orientation.signs 32 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031)) = box27686_17_gram857_run32 := by decide +kernel

private def box27686_17_gram857_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram857_run32.bind (run row27686Orientation.signs 8 0x97657632967195717621762063b961a9))).map Grid.toRows)
private def box27686_17_gram857_run64 : Option (Grid 12) := box27686_17_gram857_run64Rows.map Grid.ofRows
private theorem box27686_17_gram857_run64_eq : (box27686_17_gram857_run32.bind (run row27686Orientation.signs 8 0x97657632967195717621762063b961a9)) = box27686_17_gram857_run64 := by decide +kernel

private theorem box27686_17_gram857_run : box27686_17_gram855_right.bind (run row27686Orientation.signs 72 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031917497837653637287a1534198a38193765398436372847154715371403184a03270a94087a38493a983a07380739143a072607287a175a1a471a37143717031) = box27686_17_gram857_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031917497837653637287a1534198a38193765398436372847154715371403184a03270a94087a38493a983a07380739143a072607287a175a1a471a37143717031 box27686_17_gram857_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031 box27686_17_gram857_run32_eq (box27686_17_gram857_run64_eq))

def box27686_17_gram857 : Tree 12 := .close 72 0x97657632967195717621762063b961a960a996b8b398a685a9749173857187419731903186218490984061a591749783827321738073a653635287a184a1874190313270819352739173637270515031917497837653637287a1534198a38193765398436372847154715371403184a03270a94087a38493a983a07380739143a072607287a175a1a471a37143717031
private theorem box27686_17_gram857_checked : box27686_17_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram855_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram857_run (by decide +kernel)

def box27686_17_gram855 : Tree 12 := .split 9 0x984084a0a051a0738073507387a175a1a371 1 7 (-57337508458919) box27686_17_gram856 box27686_17_gram857
private theorem box27686_17_gram855_checked : box27686_17_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram853_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram855_run box27686_17_gram855_left_eq box27686_17_gram855_right_eq box27686_17_gram856_checked box27686_17_gram857_checked

def box27686_17_gram853 : Tree 12 := .split 13 0x849098408493403198308473807387a1437143a787a3a3717031 1 10 (103422215487222) box27686_17_gram854 box27686_17_gram855
private theorem box27686_17_gram853_checked : box27686_17_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram852_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram853_run box27686_17_gram853_left_eq box27686_17_gram853_right_eq box27686_17_gram854_checked box27686_17_gram855_checked

private def box27686_17_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram852_right.bind (run row27686Orientation.signs 32 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a198408193917384a08490984091749783807387a18193917391749783984084a08490983092308473807387a1a051403187a38493a0735073a371437170313270))).map Grid.toRows)
private def box27686_17_gram858_run0 : Option (Grid 12) := box27686_17_gram858_run0Rows.map Grid.ofRows
private theorem box27686_17_gram858_run0_eq : (box27686_17_gram852_right.bind (run row27686Orientation.signs 32 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a198408193917384a08490984091749783807387a18193917391749783984084a08490983092308473807387a1a051403187a38493a0735073a371437170313270)) = box27686_17_gram858_run0 := by decide +kernel

private def box27686_17_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram858_run0.bind (run row27686Orientation.signs 32 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a1))).map Grid.toRows)
private def box27686_17_gram858_run32 : Option (Grid 12) := box27686_17_gram858_run32Rows.map Grid.ofRows
private theorem box27686_17_gram858_run32_eq : (box27686_17_gram858_run0.bind (run row27686Orientation.signs 32 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a1)) = box27686_17_gram858_run32 := by decide +kernel

private def box27686_17_gram858_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram858_run32.bind (run row27686Orientation.signs 32 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a19031))).map Grid.toRows)
private def box27686_17_gram858_run64 : Option (Grid 12) := box27686_17_gram858_run64Rows.map Grid.ofRows
private theorem box27686_17_gram858_run64_eq : (box27686_17_gram858_run32.bind (run row27686Orientation.signs 32 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a19031)) = box27686_17_gram858_run64 := by decide +kernel

private def box27686_17_gram858_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram858_run64.bind (run row27686Orientation.signs 6 0x82a7b597b297b19771948193))).map Grid.toRows)
private def box27686_17_gram858_run96 : Option (Grid 12) := box27686_17_gram858_run96Rows.map Grid.ofRows
private theorem box27686_17_gram858_run96_eq : (box27686_17_gram858_run64.bind (run row27686Orientation.signs 6 0x82a7b597b297b19771948193)) = box27686_17_gram858_run96 := by decide +kernel

private theorem box27686_17_gram858_run : box27686_17_gram852_right.bind (run row27686Orientation.signs 102 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a198408193917384a08490984091749783807387a18193917391749783984084a08490983092308473807387a1a051403187a38493a0735073a371437170313270) = box27686_17_gram858_run96 :=
  run_from_eq row27686Orientation.signs 32 70 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a198408193917384a08490984091749783807387a18193917391749783984084a08490983092308473807387a1a051403187a38493a0735073a371437170313270 box27686_17_gram858_run0_eq (run_from_eq row27686Orientation.signs 32 38 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a1 box27686_17_gram858_run32_eq (run_from_eq row27686Orientation.signs 32 6 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a19031 box27686_17_gram858_run64_eq (box27686_17_gram858_run96_eq)))

private def box27686_17_gram858_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram858_run96 0 0 1 10 (103422215487222) false).map Grid.toRows)
private def box27686_17_gram858_left : Option (Grid 12) := box27686_17_gram858_leftRows.map Grid.ofRows
private theorem box27686_17_gram858_left_eq : splitChild? row27686Orientation.signs box27686_17_gram858_run96 0 0 1 10 (103422215487222) false = box27686_17_gram858_left := by decide +kernel

private def box27686_17_gram858_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_17_gram858_run96 0 0 1 10 (103422215487222) true).map Grid.toRows)
private def box27686_17_gram858_right : Option (Grid 12) := box27686_17_gram858_rightRows.map Grid.ofRows
private theorem box27686_17_gram858_right_eq : splitChild? row27686Orientation.signs box27686_17_gram858_run96 0 0 1 10 (103422215487222) true = box27686_17_gram858_right := by decide +kernel

private def box27686_17_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram858_left.bind (run row27686Orientation.signs 4 0x8174817387a18490))).map Grid.toRows)
private def box27686_17_gram859_run0 : Option (Grid 12) := box27686_17_gram859_run0Rows.map Grid.ofRows
private theorem box27686_17_gram859_run0_eq : (box27686_17_gram858_left.bind (run row27686Orientation.signs 4 0x8174817387a18490)) = box27686_17_gram859_run0 := by decide +kernel

private theorem box27686_17_gram859_run : box27686_17_gram858_left.bind (run row27686Orientation.signs 4 0x8174817387a18490) = box27686_17_gram859_run0 :=
  box27686_17_gram859_run0_eq

def box27686_17_gram859 : Tree 12 := .close 4 0x8174817387a18490
private theorem box27686_17_gram859_checked : box27686_17_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram858_left = true :=
  Tree.checkToFrom_close_eq box27686_17_gram859_run (by decide +kernel)

private def box27686_17_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_17_gram858_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2812180))).map Grid.toRows)
private def box27686_17_gram860_run0 : Option (Grid 12) := box27686_17_gram860_run0Rows.map Grid.ofRows
private theorem box27686_17_gram860_run0_eq : (box27686_17_gram858_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2812180)) = box27686_17_gram860_run0 := by decide +kernel

private theorem box27686_17_gram860_run : box27686_17_gram858_right.bind (run row27686Orientation.signs 5 0x52b6527375a1b2812180) = box27686_17_gram860_run0 :=
  box27686_17_gram860_run0_eq

def box27686_17_gram860 : Tree 12 := .close 5 0x52b6527375a1b2812180
private theorem box27686_17_gram860_checked : box27686_17_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram858_right = true :=
  Tree.checkToFrom_close_eq box27686_17_gram860_run (by decide +kernel)

def box27686_17_gram858 : Tree 12 := .split 102 0x82a7b597b297b197719481939783827391738173807387a1b7819571973187318031703192a0a980b1809840b098b7947194b184b084a974917481939783b083a2739173a073807387a190317031849032709840b39871947094917481939783807387a1a381a0814081987184718731903184a09174819397839173807387a19871973191748193978387a198408193917384a08490984091749783807387a18193917391749783984084a08490983092308473807387a1a051403187a38493a0735073a371437170313270 1 10 (103422215487222) box27686_17_gram859 box27686_17_gram860
private theorem box27686_17_gram858_checked : box27686_17_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram852_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram858_run box27686_17_gram858_left_eq box27686_17_gram858_right_eq box27686_17_gram859_checked box27686_17_gram860_checked

def box27686_17_gram852 : Tree 12 := .split 4 0x43a775a1a471a371 3 7 (75957669076354) box27686_17_gram853 box27686_17_gram858
private theorem box27686_17_gram852_checked : box27686_17_gram852.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram850_right = true :=
  Tree.checkToFrom_split_eq box27686_17_gram852_run box27686_17_gram852_left_eq box27686_17_gram852_right_eq box27686_17_gram853_checked box27686_17_gram858_checked

def box27686_17_gram850 : Tree 12 := .split 1 0x7031 1 10 (91901038730146) box27686_17_gram851 box27686_17_gram852
theorem box27686_17_gram850_checked : box27686_17_gram850.checkToFrom row27686Orientation.signs (fun _ => false) box27686_17_gram849_left = true :=
  Tree.checkToFrom_split_eq box27686_17_gram850_run box27686_17_gram850_left_eq box27686_17_gram850_right_eq box27686_17_gram851_checked box27686_17_gram852_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
