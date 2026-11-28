module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box05.Bounds

/-! # Gram checks for row 27686 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_5_gram935_run : box27686_5_gram919_right.bind (run row27686Orientation.signs 0 0x0) = box27686_5_gram919_right :=
  run_from_zero row27686Orientation.signs 0 box27686_5_gram919_right

private def box27686_5_gram935_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram919_right 0 0 1 7 (-34549226958885) false).map Grid.toRows)
private def box27686_5_gram935_left : Option (Grid 12) := box27686_5_gram935_leftRows.map Grid.ofRows
private theorem box27686_5_gram935_left_eq : splitChild? row27686Orientation.signs box27686_5_gram919_right 0 0 1 7 (-34549226958885) false = box27686_5_gram935_left := by decide +kernel

private def box27686_5_gram935_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram919_right 0 0 1 7 (-34549226958885) true).map Grid.toRows)
private def box27686_5_gram935_right : Option (Grid 12) := box27686_5_gram935_rightRows.map Grid.ofRows
private theorem box27686_5_gram935_right_eq : splitChild? row27686Orientation.signs box27686_5_gram919_right 0 0 1 7 (-34549226958885) true = box27686_5_gram935_right := by decide +kernel

private def box27686_5_gram936_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram935_left.bind (run row27686Orientation.signs 7 0x84a7807387a175a1a47187317031))).map Grid.toRows)
private def box27686_5_gram936_run0 : Option (Grid 12) := box27686_5_gram936_run0Rows.map Grid.ofRows
private theorem box27686_5_gram936_run0_eq : (box27686_5_gram935_left.bind (run row27686Orientation.signs 7 0x84a7807387a175a1a47187317031)) = box27686_5_gram936_run0 := by decide +kernel

private theorem box27686_5_gram936_run : box27686_5_gram935_left.bind (run row27686Orientation.signs 7 0x84a7807387a175a1a47187317031) = box27686_5_gram936_run0 :=
  box27686_5_gram936_run0_eq

private def box27686_5_gram936_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram936_run0 0 0 3 7 (120265986946169) false).map Grid.toRows)
private def box27686_5_gram936_left : Option (Grid 12) := box27686_5_gram936_leftRows.map Grid.ofRows
private theorem box27686_5_gram936_left_eq : splitChild? row27686Orientation.signs box27686_5_gram936_run0 0 0 3 7 (120265986946169) false = box27686_5_gram936_left := by decide +kernel

private def box27686_5_gram936_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram936_run0 0 0 3 7 (120265986946169) true).map Grid.toRows)
private def box27686_5_gram936_right : Option (Grid 12) := box27686_5_gram936_rightRows.map Grid.ofRows
private theorem box27686_5_gram936_right_eq : splitChild? row27686Orientation.signs box27686_5_gram936_run0 0 0 3 7 (120265986946169) true = box27686_5_gram936_right := by decide +kernel

private def box27686_5_gram937_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram936_left.bind (run row27686Orientation.signs 32 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174b1938193b78397839183b08382738173807387a1408184719731873184909840b39891748193978391738173807387a198409174978381734081703184909840))).map Grid.toRows)
private def box27686_5_gram937_run0 : Option (Grid 12) := box27686_5_gram937_run0Rows.map Grid.ofRows
private theorem box27686_5_gram937_run0_eq : (box27686_5_gram936_left.bind (run row27686Orientation.signs 32 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174b1938193b78397839183b08382738173807387a1408184719731873184909840b39891748193978391738173807387a198409174978381734081703184909840)) = box27686_5_gram937_run0 := by decide +kernel

private def box27686_5_gram937_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram937_run0.bind (run row27686Orientation.signs 32 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174))).map Grid.toRows)
private def box27686_5_gram937_run32 : Option (Grid 12) := box27686_5_gram937_run32Rows.map Grid.ofRows
private theorem box27686_5_gram937_run32_eq : (box27686_5_gram937_run0.bind (run row27686Orientation.signs 32 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174)) = box27686_5_gram937_run32 := by decide +kernel

private def box27686_5_gram937_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram937_run32.bind (run row27686Orientation.signs 2 0xb082b072))).map Grid.toRows)
private def box27686_5_gram937_run64 : Option (Grid 12) := box27686_5_gram937_run64Rows.map Grid.ofRows
private theorem box27686_5_gram937_run64_eq : (box27686_5_gram937_run32.bind (run row27686Orientation.signs 2 0xb082b072)) = box27686_5_gram937_run64 := by decide +kernel

private theorem box27686_5_gram937_run : box27686_5_gram936_left.bind (run row27686Orientation.signs 66 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174b1938193b78397839183b08382738173807387a1408184719731873184909840b39891748193978391738173807387a198409174978381734081703184909840) = box27686_5_gram937_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174b1938193b78397839183b08382738173807387a1408184719731873184909840b39891748193978391738173807387a198409174978381734081703184909840 box27686_5_gram937_run0_eq (run_from_eq row27686Orientation.signs 32 2 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174 box27686_5_gram937_run32_eq (box27686_5_gram937_run64_eq))

def box27686_5_gram937 : Tree 12 := .close 66 0xb082b072b76282b1b2817081827180312180b198b09882a7b197718491748193978391838173807387a1b78187419731903170318490b1809840b09884a7a48771949174b1938193b78397839183b08382738173807387a1408184719731873184909840b39891748193978391738173807387a198409174978381734081703184909840
private theorem box27686_5_gram937_checked : box27686_5_gram937.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram936_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram937_run (by decide +kernel)

private def box27686_5_gram938_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram936_right.bind (run row27686Orientation.signs 32 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a081708140818471a2719031503184902180984084a782a79287917497839183b083827391738173a07380735073408184715471a3715371327187317531703184909840))).map Grid.toRows)
private def box27686_5_gram938_run0 : Option (Grid 12) := box27686_5_gram938_run0Rows.map Grid.ofRows
private theorem box27686_5_gram938_run0_eq : (box27686_5_gram936_right.bind (run row27686Orientation.signs 32 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a081708140818471a2719031503184902180984084a782a79287917497839183b083827391738173a07380735073408184715471a3715371327187317531703184909840)) = box27686_5_gram938_run0 := by decide +kernel

private def box27686_5_gram938_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram938_run0.bind (run row27686Orientation.signs 32 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a0817081))).map Grid.toRows)
private def box27686_5_gram938_run32 : Option (Grid 12) := box27686_5_gram938_run32Rows.map Grid.ofRows
private theorem box27686_5_gram938_run32_eq : (box27686_5_gram938_run0.bind (run row27686Orientation.signs 32 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a0817081)) = box27686_5_gram938_run32 := by decide +kernel

private def box27686_5_gram938_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram938_run32.bind (run row27686Orientation.signs 32 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081))).map Grid.toRows)
private def box27686_5_gram938_run64 : Option (Grid 12) := box27686_5_gram938_run64Rows.map Grid.ofRows
private theorem box27686_5_gram938_run64_eq : (box27686_5_gram938_run32.bind (run row27686Orientation.signs 32 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081)) = box27686_5_gram938_run64 := by decide +kernel

private def box27686_5_gram938_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram938_run64.bind (run row27686Orientation.signs 19 0xb065b09460848073b453649264726072b56287a152a1b481b281408154715271427187415341))).map Grid.toRows)
private def box27686_5_gram938_run96 : Option (Grid 12) := box27686_5_gram938_run96Rows.map Grid.ofRows
private theorem box27686_5_gram938_run96_eq : (box27686_5_gram938_run64.bind (run row27686Orientation.signs 19 0xb065b09460848073b453649264726072b56287a152a1b481b281408154715271427187415341)) = box27686_5_gram938_run96 := by decide +kernel

private theorem box27686_5_gram938_run : box27686_5_gram936_right.bind (run row27686Orientation.signs 115 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a081708140818471a2719031503184902180984084a782a79287917497839183b083827391738173a07380735073408184715471a3715371327187317531703184909840) = box27686_5_gram938_run96 :=
  run_from_eq row27686Orientation.signs 32 83 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a081708140818471a2719031503184902180984084a782a79287917497839183b083827391738173a07380735073408184715471a3715371327187317531703184909840 box27686_5_gram938_run0_eq (run_from_eq row27686Orientation.signs 32 51 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a0817081 box27686_5_gram938_run32_eq (run_from_eq row27686Orientation.signs 32 19 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081 box27686_5_gram938_run64_eq (box27686_5_gram938_run96_eq)))

def box27686_5_gram938 : Tree 12 := .close 115 0xb065b09460848073b453649264726072b56287a152a1b481b28140815471527142718741534184a092a08490a9802180a9408240862086b9b398b19884a743a782a742a7b597b197a387a08771847084917481939783918381738073b792967287a1b781a081408195718271954197318731543192319031602184a092a0b7908490a980a4804280b1809840b09843a79174b1938193978391838173807376a287a1a081708140818471a2719031503184902180984084a782a79287917497839183b083827391738173a07380735073408184715471a3715371327187317531703184909840
private theorem box27686_5_gram938_checked : box27686_5_gram938.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram936_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram938_run (by decide +kernel)

def box27686_5_gram936 : Tree 12 := .split 7 0x84a7807387a175a1a47187317031 3 7 (120265986946169) box27686_5_gram937 box27686_5_gram938
private theorem box27686_5_gram936_checked : box27686_5_gram936.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram935_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram936_run box27686_5_gram936_left_eq box27686_5_gram936_right_eq box27686_5_gram937_checked box27686_5_gram938_checked

private def box27686_5_gram939_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram935_right.bind (run row27686Orientation.signs 4 0xa273327075a17031))).map Grid.toRows)
private def box27686_5_gram939_run0 : Option (Grid 12) := box27686_5_gram939_run0Rows.map Grid.ofRows
private theorem box27686_5_gram939_run0_eq : (box27686_5_gram935_right.bind (run row27686Orientation.signs 4 0xa273327075a17031)) = box27686_5_gram939_run0 := by decide +kernel

private theorem box27686_5_gram939_run : box27686_5_gram935_right.bind (run row27686Orientation.signs 4 0xa273327075a17031) = box27686_5_gram939_run0 :=
  box27686_5_gram939_run0_eq

private def box27686_5_gram939_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram939_run0 0 0 3 7 (120265986946169) false).map Grid.toRows)
private def box27686_5_gram939_left : Option (Grid 12) := box27686_5_gram939_leftRows.map Grid.ofRows
private theorem box27686_5_gram939_left_eq : splitChild? row27686Orientation.signs box27686_5_gram939_run0 0 0 3 7 (120265986946169) false = box27686_5_gram939_left := by decide +kernel

private def box27686_5_gram939_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram939_run0 0 0 3 7 (120265986946169) true).map Grid.toRows)
private def box27686_5_gram939_right : Option (Grid 12) := box27686_5_gram939_rightRows.map Grid.ofRows
private theorem box27686_5_gram939_right_eq : splitChild? row27686Orientation.signs box27686_5_gram939_run0 0 0 3 7 (120265986946169) true = box27686_5_gram939_right := by decide +kernel

private def box27686_5_gram940_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram939_left.bind (run row27686Orientation.signs 3 0x327092307031))).map Grid.toRows)
private def box27686_5_gram940_run0 : Option (Grid 12) := box27686_5_gram940_run0Rows.map Grid.ofRows
private theorem box27686_5_gram940_run0_eq : (box27686_5_gram939_left.bind (run row27686Orientation.signs 3 0x327092307031)) = box27686_5_gram940_run0 := by decide +kernel

private theorem box27686_5_gram940_run : box27686_5_gram939_left.bind (run row27686Orientation.signs 3 0x327092307031) = box27686_5_gram940_run0 :=
  box27686_5_gram940_run0_eq

private def box27686_5_gram940_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram940_run0 0 0 1 10 (98805576993544) false).map Grid.toRows)
private def box27686_5_gram940_left : Option (Grid 12) := box27686_5_gram940_leftRows.map Grid.ofRows
private theorem box27686_5_gram940_left_eq : splitChild? row27686Orientation.signs box27686_5_gram940_run0 0 0 1 10 (98805576993544) false = box27686_5_gram940_left := by decide +kernel

private def box27686_5_gram940_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram940_run0 0 0 1 10 (98805576993544) true).map Grid.toRows)
private def box27686_5_gram940_right : Option (Grid 12) := box27686_5_gram940_rightRows.map Grid.ofRows
private theorem box27686_5_gram940_right_eq : splitChild? row27686Orientation.signs box27686_5_gram940_run0 0 0 1 10 (98805576993544) true = box27686_5_gram940_right := by decide +kernel

private def box27686_5_gram941_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram940_left.bind (run row27686Orientation.signs 8 0x40518173507387a1537175a154a1a471))).map Grid.toRows)
private def box27686_5_gram941_run0 : Option (Grid 12) := box27686_5_gram941_run0Rows.map Grid.ofRows
private theorem box27686_5_gram941_run0_eq : (box27686_5_gram940_left.bind (run row27686Orientation.signs 8 0x40518173507387a1537175a154a1a471)) = box27686_5_gram941_run0 := by decide +kernel

private theorem box27686_5_gram941_run : box27686_5_gram940_left.bind (run row27686Orientation.signs 8 0x40518173507387a1537175a154a1a471) = box27686_5_gram941_run0 :=
  box27686_5_gram941_run0_eq

private def box27686_5_gram941_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram941_run0 0 0 1 7 (-25419941028417) false).map Grid.toRows)
private def box27686_5_gram941_left : Option (Grid 12) := box27686_5_gram941_leftRows.map Grid.ofRows
private theorem box27686_5_gram941_left_eq : splitChild? row27686Orientation.signs box27686_5_gram941_run0 0 0 1 7 (-25419941028417) false = box27686_5_gram941_left := by decide +kernel

private def box27686_5_gram941_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_5_gram941_run0 0 0 1 7 (-25419941028417) true).map Grid.toRows)
private def box27686_5_gram941_right : Option (Grid 12) := box27686_5_gram941_rightRows.map Grid.ofRows
private theorem box27686_5_gram941_right_eq : splitChild? row27686Orientation.signs box27686_5_gram941_run0 0 0 1 7 (-25419941028417) true = box27686_5_gram941_right := by decide +kernel

private def box27686_5_gram942_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram941_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a68596728571a0518541503192a08490a980a94098408640978381738073975364536472607287a142a140818471547153714371a2717651954184a0849098302130632043a732a78173a07380739143a072607287a175a154a1a4715471a3716371437176517031))).map Grid.toRows)
private def box27686_5_gram942_run0 : Option (Grid 12) := box27686_5_gram942_run0Rows.map Grid.ofRows
private theorem box27686_5_gram942_run0_eq : (box27686_5_gram941_left.bind (run row27686Orientation.signs 32 0x7680762086b960a996b8a68596728571a0518541503192a08490a980a94098408640978381738073975364536472607287a142a140818471547153714371a2717651954184a0849098302130632043a732a78173a07380739143a072607287a175a154a1a4715471a3716371437176517031)) = box27686_5_gram942_run0 := by decide +kernel

private def box27686_5_gram942_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram942_run0.bind (run row27686Orientation.signs 25 0x7680762086b960a996b8a68596728571a0518541503192a08490a980a94098408640978381738073975364536472607287a1))).map Grid.toRows)
private def box27686_5_gram942_run32 : Option (Grid 12) := box27686_5_gram942_run32Rows.map Grid.ofRows
private theorem box27686_5_gram942_run32_eq : (box27686_5_gram942_run0.bind (run row27686Orientation.signs 25 0x7680762086b960a996b8a68596728571a0518541503192a08490a980a94098408640978381738073975364536472607287a1)) = box27686_5_gram942_run32 := by decide +kernel

private theorem box27686_5_gram942_run : box27686_5_gram941_left.bind (run row27686Orientation.signs 57 0x7680762086b960a996b8a68596728571a0518541503192a08490a980a94098408640978381738073975364536472607287a142a140818471547153714371a2717651954184a0849098302130632043a732a78173a07380739143a072607287a175a154a1a4715471a3716371437176517031) = box27686_5_gram942_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x7680762086b960a996b8a68596728571a0518541503192a08490a980a94098408640978381738073975364536472607287a142a140818471547153714371a2717651954184a0849098302130632043a732a78173a07380739143a072607287a175a154a1a4715471a3716371437176517031 box27686_5_gram942_run0_eq (box27686_5_gram942_run32_eq)

def box27686_5_gram942 : Tree 12 := .close 57 0x7680762086b960a996b8a68596728571a0518541503192a08490a980a94098408640978381738073975364536472607287a142a140818471547153714371a2717651954184a0849098302130632043a732a78173a07380739143a072607287a175a154a1a4715471a3716371437176517031
private theorem box27686_5_gram942_checked : box27686_5_gram942.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram941_left = true :=
  Tree.checkToFrom_close_eq box27686_5_gram942_run (by decide +kernel)

private def box27686_5_gram943_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram941_right.bind (run row27686Orientation.signs 29 0x21868675617582658573827352a186718571527176212130321021a7615287a152a1a271527176512130321021a75371a271213032a775a1a371))).map Grid.toRows)
private def box27686_5_gram943_run0 : Option (Grid 12) := box27686_5_gram943_run0Rows.map Grid.ofRows
private theorem box27686_5_gram943_run0_eq : (box27686_5_gram941_right.bind (run row27686Orientation.signs 29 0x21868675617582658573827352a186718571527176212130321021a7615287a152a1a271527176512130321021a75371a271213032a775a1a371)) = box27686_5_gram943_run0 := by decide +kernel

private theorem box27686_5_gram943_run : box27686_5_gram941_right.bind (run row27686Orientation.signs 29 0x21868675617582658573827352a186718571527176212130321021a7615287a152a1a271527176512130321021a75371a271213032a775a1a371) = box27686_5_gram943_run0 :=
  box27686_5_gram943_run0_eq

def box27686_5_gram943 : Tree 12 := .close 29 0x21868675617582658573827352a186718571527176212130321021a7615287a152a1a271527176512130321021a75371a271213032a775a1a371
private theorem box27686_5_gram943_checked : box27686_5_gram943.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram941_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram943_run (by decide +kernel)

def box27686_5_gram941 : Tree 12 := .split 8 0x40518173507387a1537175a154a1a471 1 7 (-25419941028417) box27686_5_gram942 box27686_5_gram943
private theorem box27686_5_gram941_checked : box27686_5_gram941.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram940_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram941_run box27686_5_gram941_left_eq box27686_5_gram941_right_eq box27686_5_gram942_checked box27686_5_gram943_checked

private def box27686_5_gram944_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram940_right.bind (run row27686Orientation.signs 28 0x8176617587a3a37276212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371))).map Grid.toRows)
private def box27686_5_gram944_run0 : Option (Grid 12) := box27686_5_gram944_run0Rows.map Grid.ofRows
private theorem box27686_5_gram944_run0_eq : (box27686_5_gram940_right.bind (run row27686Orientation.signs 28 0x8176617587a3a37276212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371)) = box27686_5_gram944_run0 := by decide +kernel

private theorem box27686_5_gram944_run : box27686_5_gram940_right.bind (run row27686Orientation.signs 28 0x8176617587a3a37276212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371) = box27686_5_gram944_run0 :=
  box27686_5_gram944_run0_eq

def box27686_5_gram944 : Tree 12 := .close 28 0x8176617587a3a37276212130321032a721a761a5a271a621a3212130321021a7615252a1a27152712130321021a7a271213032a775a1a371
private theorem box27686_5_gram944_checked : box27686_5_gram944.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram940_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram944_run (by decide +kernel)

def box27686_5_gram940 : Tree 12 := .split 3 0x327092307031 1 10 (98805576993544) box27686_5_gram941 box27686_5_gram944
private theorem box27686_5_gram940_checked : box27686_5_gram940.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram939_left = true :=
  Tree.checkToFrom_split_eq box27686_5_gram940_run box27686_5_gram940_left_eq box27686_5_gram940_right_eq box27686_5_gram941_checked box27686_5_gram944_checked

private def box27686_5_gram945_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram939_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867176212130321021a761a576a29571a271a6212130321061a59783a62121306120321021a7a27198302130321021a78073914387a1a2712130321021a7a271213032a76072a371437187317031))).map Grid.toRows)
private def box27686_5_gram945_run0 : Option (Grid 12) := box27686_5_gram945_run0Rows.map Grid.ofRows
private theorem box27686_5_gram945_run0_eq : (box27686_5_gram939_right.bind (run row27686Orientation.signs 32 0x86b996b898b69675867176212130321021a761a576a29571a271a6212130321061a59783a62121306120321021a7a27198302130321021a78073914387a1a2712130321021a7a271213032a76072a371437187317031)) = box27686_5_gram945_run0 := by decide +kernel

private def box27686_5_gram945_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_5_gram945_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69675867176212130321021a761a576a2))).map Grid.toRows)
private def box27686_5_gram945_run32 : Option (Grid 12) := box27686_5_gram945_run32Rows.map Grid.ofRows
private theorem box27686_5_gram945_run32_eq : (box27686_5_gram945_run0.bind (run row27686Orientation.signs 11 0x86b996b898b69675867176212130321021a761a576a2)) = box27686_5_gram945_run32 := by decide +kernel

private theorem box27686_5_gram945_run : box27686_5_gram939_right.bind (run row27686Orientation.signs 43 0x86b996b898b69675867176212130321021a761a576a29571a271a6212130321061a59783a62121306120321021a7a27198302130321021a78073914387a1a2712130321021a7a271213032a76072a371437187317031) = box27686_5_gram945_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x86b996b898b69675867176212130321021a761a576a29571a271a6212130321061a59783a62121306120321021a7a27198302130321021a78073914387a1a2712130321021a7a271213032a76072a371437187317031 box27686_5_gram945_run0_eq (box27686_5_gram945_run32_eq)

def box27686_5_gram945 : Tree 12 := .close 43 0x86b996b898b69675867176212130321021a761a576a29571a271a6212130321061a59783a62121306120321021a7a27198302130321021a78073914387a1a2712130321021a7a271213032a76072a371437187317031
private theorem box27686_5_gram945_checked : box27686_5_gram945.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram939_right = true :=
  Tree.checkToFrom_close_eq box27686_5_gram945_run (by decide +kernel)

def box27686_5_gram939 : Tree 12 := .split 4 0xa273327075a17031 3 7 (120265986946169) box27686_5_gram940 box27686_5_gram945
private theorem box27686_5_gram939_checked : box27686_5_gram939.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram935_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram939_run box27686_5_gram939_left_eq box27686_5_gram939_right_eq box27686_5_gram940_checked box27686_5_gram945_checked

def box27686_5_gram935 : Tree 12 := .split 0 0x0 1 7 (-34549226958885) box27686_5_gram936 box27686_5_gram939
theorem box27686_5_gram935_checked : box27686_5_gram935.checkToFrom row27686Orientation.signs (fun _ => false) box27686_5_gram919_right = true :=
  Tree.checkToFrom_split_eq box27686_5_gram935_run box27686_5_gram935_left_eq box27686_5_gram935_right_eq box27686_5_gram936_checked box27686_5_gram939_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
