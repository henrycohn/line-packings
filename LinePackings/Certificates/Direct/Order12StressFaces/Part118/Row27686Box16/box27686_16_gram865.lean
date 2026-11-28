module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_16_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram864_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_16_gram865_run0 : Option (Grid 12) := box27686_16_gram865_run0Rows.map Grid.ofRows
private theorem box27686_16_gram865_run0_eq : (box27686_16_gram864_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_16_gram865_run0 := by decide +kernel

private theorem box27686_16_gram865_run : box27686_16_gram864_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_16_gram865_run0 :=
  box27686_16_gram865_run0_eq

private def box27686_16_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram865_run0 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram865_left : Option (Grid 12) := box27686_16_gram865_leftRows.map Grid.ofRows
private theorem box27686_16_gram865_left_eq : splitChild? row27686Orientation.signs box27686_16_gram865_run0 0 0 1 10 (91492429629098) false = box27686_16_gram865_left := by decide +kernel

private def box27686_16_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram865_run0 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram865_right : Option (Grid 12) := box27686_16_gram865_rightRows.map Grid.ofRows
private theorem box27686_16_gram865_right_eq : splitChild? row27686Orientation.signs box27686_16_gram865_run0 0 0 1 10 (91492429629098) true = box27686_16_gram865_right := by decide +kernel

private def box27686_16_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram865_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819340819174978391738173807387a184a1a481873184a0849098408193a081408184a08490918091749783817387a1a081a051983081738073507387a175a1a471))).map Grid.toRows)
private def box27686_16_gram866_run0 : Option (Grid 12) := box27686_16_gram866_run0Rows.map Grid.ofRows
private theorem box27686_16_gram866_run0_eq : (box27686_16_gram865_left.bind (run row27686Orientation.signs 32 0x8174817387a184909840819340819174978391738173807387a184a1a481873184a0849098408193a081408184a08490918091749783817387a1a081a051983081738073507387a175a1a471)) = box27686_16_gram866_run0 := by decide +kernel

private def box27686_16_gram866_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram866_run0.bind (run row27686Orientation.signs 6 0x8174817387a1849098408193))).map Grid.toRows)
private def box27686_16_gram866_run32 : Option (Grid 12) := box27686_16_gram866_run32Rows.map Grid.ofRows
private theorem box27686_16_gram866_run32_eq : (box27686_16_gram866_run0.bind (run row27686Orientation.signs 6 0x8174817387a1849098408193)) = box27686_16_gram866_run32 := by decide +kernel

private theorem box27686_16_gram866_run : box27686_16_gram865_left.bind (run row27686Orientation.signs 38 0x8174817387a184909840819340819174978391738173807387a184a1a481873184a0849098408193a081408184a08490918091749783817387a1a081a051983081738073507387a175a1a471) = box27686_16_gram866_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x8174817387a184909840819340819174978391738173807387a184a1a481873184a0849098408193a081408184a08490918091749783817387a1a081a051983081738073507387a175a1a471 box27686_16_gram866_run0_eq (box27686_16_gram866_run32_eq)

def box27686_16_gram866 : Tree 12 := .close 38 0x8174817387a184909840819340819174978391738173807387a184a1a481873184a0849098408193a081408184a08490918091749783817387a1a081a051983081738073507387a175a1a471
private theorem box27686_16_gram866_checked : box27686_16_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram865_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram866_run (by decide +kernel)

private def box27686_16_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram865_right.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_16_gram867_run0 : Option (Grid 12) := box27686_16_gram867_run0Rows.map Grid.ofRows
private theorem box27686_16_gram867_run0_eq : (box27686_16_gram865_right.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_16_gram867_run0 := by decide +kernel

private theorem box27686_16_gram867_run : box27686_16_gram865_right.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_16_gram867_run0 :=
  box27686_16_gram867_run0_eq

private def box27686_16_gram867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram867_run0 0 0 3 7 (99490919982621) false).map Grid.toRows)
private def box27686_16_gram867_left : Option (Grid 12) := box27686_16_gram867_leftRows.map Grid.ofRows
private theorem box27686_16_gram867_left_eq : splitChild? row27686Orientation.signs box27686_16_gram867_run0 0 0 3 7 (99490919982621) false = box27686_16_gram867_left := by decide +kernel

private def box27686_16_gram867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram867_run0 0 0 3 7 (99490919982621) true).map Grid.toRows)
private def box27686_16_gram867_right : Option (Grid 12) := box27686_16_gram867_rightRows.map Grid.ofRows
private theorem box27686_16_gram867_right_eq : splitChild? row27686Orientation.signs box27686_16_gram867_run0 0 0 3 7 (99490919982621) true = box27686_16_gram867_right := by decide +kernel

private def box27686_16_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram867_left.bind (run row27686Orientation.signs 10 0xa941403192304371a05143a787a35073a3713270))).map Grid.toRows)
private def box27686_16_gram868_run0 : Option (Grid 12) := box27686_16_gram868_run0Rows.map Grid.ofRows
private theorem box27686_16_gram868_run0_eq : (box27686_16_gram867_left.bind (run row27686Orientation.signs 10 0xa941403192304371a05143a787a35073a3713270)) = box27686_16_gram868_run0 := by decide +kernel

private theorem box27686_16_gram868_run : box27686_16_gram867_left.bind (run row27686Orientation.signs 10 0xa941403192304371a05143a787a35073a3713270) = box27686_16_gram868_run0 :=
  box27686_16_gram868_run0_eq

private def box27686_16_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram868_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram868_left : Option (Grid 12) := box27686_16_gram868_leftRows.map Grid.ofRows
private theorem box27686_16_gram868_left_eq : splitChild? row27686Orientation.signs box27686_16_gram868_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram868_left := by decide +kernel

private def box27686_16_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram868_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram868_right : Option (Grid 12) := box27686_16_gram868_rightRows.map Grid.ofRows
private theorem box27686_16_gram868_right_eq : splitChild? row27686Orientation.signs box27686_16_gram868_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram868_right := by decide +kernel

private def box27686_16_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram868_left.bind (run row27686Orientation.signs 21 0x87a18731819391739840917484939783807387a198a0a940984084a787a3a0738073a471a37187317031))).map Grid.toRows)
private def box27686_16_gram869_run0 : Option (Grid 12) := box27686_16_gram869_run0Rows.map Grid.ofRows
private theorem box27686_16_gram869_run0_eq : (box27686_16_gram868_left.bind (run row27686Orientation.signs 21 0x87a18731819391739840917484939783807387a198a0a940984084a787a3a0738073a471a37187317031)) = box27686_16_gram869_run0 := by decide +kernel

private theorem box27686_16_gram869_run : box27686_16_gram868_left.bind (run row27686Orientation.signs 21 0x87a18731819391739840917484939783807387a198a0a940984084a787a3a0738073a471a37187317031) = box27686_16_gram869_run0 :=
  box27686_16_gram869_run0_eq

def box27686_16_gram869 : Tree 12 := .close 21 0x87a18731819391739840917484939783807387a198a0a940984084a787a3a0738073a471a37187317031
private theorem box27686_16_gram869_checked : box27686_16_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram868_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram869_run (by decide +kernel)

private def box27686_16_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram868_right.bind (run row27686Orientation.signs 32 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a18471874184909840917481939783807387a18471917484938193a98397835273a271534198a084a02173807387a140313270a94084a787a3a273a0739143a07275a15471a37143717031))).map Grid.toRows)
private def box27686_16_gram870_run0 : Option (Grid 12) := box27686_16_gram870_run0Rows.map Grid.ofRows
private theorem box27686_16_gram870_run0_eq : (box27686_16_gram868_right.bind (run row27686Orientation.signs 32 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a18471874184909840917481939783807387a18471917484938193a98397835273a271534198a084a02173807387a140313270a94084a787a3a273a0739143a07275a15471a37143717031)) = box27686_16_gram870_run0 := by decide +kernel

private def box27686_16_gram870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram870_run0.bind (run row27686Orientation.signs 32 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a184718741849098409174))).map Grid.toRows)
private def box27686_16_gram870_run32 : Option (Grid 12) := box27686_16_gram870_run32Rows.map Grid.ofRows
private theorem box27686_16_gram870_run32_eq : (box27686_16_gram870_run0.bind (run row27686Orientation.signs 32 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a184718741849098409174)) = box27686_16_gram870_run32 := by decide +kernel

private def box27686_16_gram870_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram870_run32.bind (run row27686Orientation.signs 15 0x52b6b562b281827187312180b19882a7b597b297b1979174819397838273))).map Grid.toRows)
private def box27686_16_gram870_run64 : Option (Grid 12) := box27686_16_gram870_run64Rows.map Grid.ofRows
private theorem box27686_16_gram870_run64_eq : (box27686_16_gram870_run32.bind (run row27686Orientation.signs 15 0x52b6b562b281827187312180b19882a7b597b297b1979174819397838273)) = box27686_16_gram870_run64 := by decide +kernel

private theorem box27686_16_gram870_run : box27686_16_gram868_right.bind (run row27686Orientation.signs 79 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a18471874184909840917481939783807387a18471917484938193a98397835273a271534198a084a02173807387a140313270a94084a787a3a273a0739143a07275a15471a37143717031) = box27686_16_gram870_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a18471874184909840917481939783807387a18471917484938193a98397835273a271534198a084a02173807387a140313270a94084a787a3a273a0739143a07275a15471a37143717031 box27686_16_gram870_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a184718741849098409174 box27686_16_gram870_run32_eq (box27686_16_gram870_run64_eq))

def box27686_16_gram870 : Tree 12 := .close 79 0x52b6b562b281827187312180b19882a7b597b297b197917481939783827391738173807387a1b78195719731873192a09174b79381939783b1839173817387a1a9409840b398b1849174819397839173807387a18471874184909840917481939783807387a18471917484938193a98397835273a271534198a084a02173807387a140313270a94084a787a3a273a0739143a07275a15471a37143717031
private theorem box27686_16_gram870_checked : box27686_16_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram868_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram870_run (by decide +kernel)

def box27686_16_gram868 : Tree 12 := .split 10 0xa941403192304371a05143a787a35073a3713270 1 7 (-56861732013596) box27686_16_gram869 box27686_16_gram870
private theorem box27686_16_gram868_checked : box27686_16_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram867_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram868_run box27686_16_gram868_left_eq box27686_16_gram868_right_eq box27686_16_gram869_checked box27686_16_gram870_checked

private def box27686_16_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram867_right.bind (run row27686Orientation.signs 3 0xa051a9415073))).map Grid.toRows)
private def box27686_16_gram871_run0 : Option (Grid 12) := box27686_16_gram871_run0Rows.map Grid.ofRows
private theorem box27686_16_gram871_run0_eq : (box27686_16_gram867_right.bind (run row27686Orientation.signs 3 0xa051a9415073)) = box27686_16_gram871_run0 := by decide +kernel

private theorem box27686_16_gram871_run : box27686_16_gram867_right.bind (run row27686Orientation.signs 3 0xa051a9415073) = box27686_16_gram871_run0 :=
  box27686_16_gram871_run0_eq

private def box27686_16_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram871_run0 0 0 1 7 (-56861732013596) false).map Grid.toRows)
private def box27686_16_gram871_left : Option (Grid 12) := box27686_16_gram871_leftRows.map Grid.ofRows
private theorem box27686_16_gram871_left_eq : splitChild? row27686Orientation.signs box27686_16_gram871_run0 0 0 1 7 (-56861732013596) false = box27686_16_gram871_left := by decide +kernel

private def box27686_16_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram871_run0 0 0 1 7 (-56861732013596) true).map Grid.toRows)
private def box27686_16_gram871_right : Option (Grid 12) := box27686_16_gram871_rightRows.map Grid.ofRows
private theorem box27686_16_gram871_right_eq : splitChild? row27686Orientation.signs box27686_16_gram871_run0 0 0 1 7 (-56861732013596) true = box27686_16_gram871_right := by decide +kernel

private def box27686_16_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram871_left.bind (run row27686Orientation.signs 30 0xa84181a0a480a180a0848193917384a08490a480981084a79174849397838173807387a1403198a0a940983087a3a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_16_gram872_run0 : Option (Grid 12) := box27686_16_gram872_run0Rows.map Grid.ofRows
private theorem box27686_16_gram872_run0_eq : (box27686_16_gram871_left.bind (run row27686Orientation.signs 30 0xa84181a0a480a180a0848193917384a08490a480981084a79174849397838173807387a1403198a0a940983087a3a0738073a471a371437187317031)) = box27686_16_gram872_run0 := by decide +kernel

private theorem box27686_16_gram872_run : box27686_16_gram871_left.bind (run row27686Orientation.signs 30 0xa84181a0a480a180a0848193917384a08490a480981084a79174849397838173807387a1403198a0a940983087a3a0738073a471a371437187317031) = box27686_16_gram872_run0 :=
  box27686_16_gram872_run0_eq

def box27686_16_gram872 : Tree 12 := .close 30 0xa84181a0a480a180a0848193917384a08490a480981084a79174849397838173807387a1403198a0a940983087a3a0738073a471a371437187317031
private theorem box27686_16_gram872_checked : box27686_16_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram871_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram872_run (by decide +kernel)

private def box27686_16_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram871_right.bind (run row27686Orientation.signs 32 0x7251752152b6b28182715271218082a7b597b1979174978382738173807387a1b78195718731b197917481939783917387a1b78197318731b1849174b7939783b183817387a18193b3989174978387a1819398409174978398a084a08490807387a14031a94084a787a38493a073914375a1a471a371437187317031))).map Grid.toRows)
private def box27686_16_gram873_run0 : Option (Grid 12) := box27686_16_gram873_run0Rows.map Grid.ofRows
private theorem box27686_16_gram873_run0_eq : (box27686_16_gram871_right.bind (run row27686Orientation.signs 32 0x7251752152b6b28182715271218082a7b597b1979174978382738173807387a1b78195718731b197917481939783917387a1b78197318731b1849174b7939783b183817387a18193b3989174978387a1819398409174978398a084a08490807387a14031a94084a787a38493a073914375a1a471a371437187317031)) = box27686_16_gram873_run0 := by decide +kernel

private def box27686_16_gram873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram873_run0.bind (run row27686Orientation.signs 30 0x7251752152b6b28182715271218082a7b597b1979174978382738173807387a1b78195718731b197917481939783917387a1b78197318731b1849174))).map Grid.toRows)
private def box27686_16_gram873_run32 : Option (Grid 12) := box27686_16_gram873_run32Rows.map Grid.ofRows
private theorem box27686_16_gram873_run32_eq : (box27686_16_gram873_run0.bind (run row27686Orientation.signs 30 0x7251752152b6b28182715271218082a7b597b1979174978382738173807387a1b78195718731b197917481939783917387a1b78197318731b1849174)) = box27686_16_gram873_run32 := by decide +kernel

private theorem box27686_16_gram873_run : box27686_16_gram871_right.bind (run row27686Orientation.signs 62 0x7251752152b6b28182715271218082a7b597b1979174978382738173807387a1b78195718731b197917481939783917387a1b78197318731b1849174b7939783b183817387a18193b3989174978387a1819398409174978398a084a08490807387a14031a94084a787a38493a073914375a1a471a371437187317031) = box27686_16_gram873_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x7251752152b6b28182715271218082a7b597b1979174978382738173807387a1b78195718731b197917481939783917387a1b78197318731b1849174b7939783b183817387a18193b3989174978387a1819398409174978398a084a08490807387a14031a94084a787a38493a073914375a1a471a371437187317031 box27686_16_gram873_run0_eq (box27686_16_gram873_run32_eq)

def box27686_16_gram873 : Tree 12 := .close 62 0x7251752152b6b28182715271218082a7b597b1979174978382738173807387a1b78195718731b197917481939783917387a1b78197318731b1849174b7939783b183817387a18193b3989174978387a1819398409174978398a084a08490807387a14031a94084a787a38493a073914375a1a471a371437187317031
private theorem box27686_16_gram873_checked : box27686_16_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram871_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram873_run (by decide +kernel)

def box27686_16_gram871 : Tree 12 := .split 3 0xa051a9415073 1 7 (-56861732013596) box27686_16_gram872 box27686_16_gram873
private theorem box27686_16_gram871_checked : box27686_16_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram867_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram871_run box27686_16_gram871_left_eq box27686_16_gram871_right_eq box27686_16_gram872_checked box27686_16_gram873_checked

def box27686_16_gram867 : Tree 12 := .split 2 0x75a1a471 3 7 (99490919982621) box27686_16_gram868 box27686_16_gram871
private theorem box27686_16_gram867_checked : box27686_16_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram865_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram867_run box27686_16_gram867_left_eq box27686_16_gram867_right_eq box27686_16_gram868_checked box27686_16_gram871_checked

def box27686_16_gram865 : Tree 12 := .split 2 0x84717031 1 10 (91492429629098) box27686_16_gram866 box27686_16_gram867
theorem box27686_16_gram865_checked : box27686_16_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram864_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram865_run box27686_16_gram865_left_eq box27686_16_gram865_right_eq box27686_16_gram866_checked box27686_16_gram867_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
