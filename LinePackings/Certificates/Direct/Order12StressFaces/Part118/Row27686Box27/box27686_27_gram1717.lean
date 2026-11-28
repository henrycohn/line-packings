module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1699_right.bind (run row27686Orientation.signs 11 0x21303210213032102130a27380735073a37132717031))).map Grid.toRows)
private def box27686_27_gram1717_run0 : Option (Grid 12) := box27686_27_gram1717_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1717_run0_eq : (box27686_27_gram1699_right.bind (run row27686Orientation.signs 11 0x21303210213032102130a27380735073a37132717031)) = box27686_27_gram1717_run0 := by decide +kernel

private theorem box27686_27_gram1717_run : box27686_27_gram1699_right.bind (run row27686Orientation.signs 11 0x21303210213032102130a27380735073a37132717031) = box27686_27_gram1717_run0 :=
  box27686_27_gram1717_run0_eq

private def box27686_27_gram1717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1717_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram1717_left : Option (Grid 12) := box27686_27_gram1717_leftRows.map Grid.ofRows
private theorem box27686_27_gram1717_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1717_run0 0 0 1 10 (107299416468302) false = box27686_27_gram1717_left := by decide +kernel

private def box27686_27_gram1717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1717_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram1717_right : Option (Grid 12) := box27686_27_gram1717_rightRows.map Grid.ofRows
private theorem box27686_27_gram1717_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1717_run0 0 0 1 10 (107299416468302) true = box27686_27_gram1717_right := by decide +kernel

private def box27686_27_gram1718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1717_left.bind (run row27686Orientation.signs 6 0x87a282a182a0a073a271a051))).map Grid.toRows)
private def box27686_27_gram1718_run0 : Option (Grid 12) := box27686_27_gram1718_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1718_run0_eq : (box27686_27_gram1717_left.bind (run row27686Orientation.signs 6 0x87a282a182a0a073a271a051)) = box27686_27_gram1718_run0 := by decide +kernel

private theorem box27686_27_gram1718_run : box27686_27_gram1717_left.bind (run row27686Orientation.signs 6 0x87a282a182a0a073a271a051) = box27686_27_gram1718_run0 :=
  box27686_27_gram1718_run0_eq

private def box27686_27_gram1718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1718_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram1718_left : Option (Grid 12) := box27686_27_gram1718_leftRows.map Grid.ofRows
private theorem box27686_27_gram1718_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1718_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram1718_left := by decide +kernel

private def box27686_27_gram1718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1718_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram1718_right : Option (Grid 12) := box27686_27_gram1718_rightRows.map Grid.ofRows
private theorem box27686_27_gram1718_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1718_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram1718_right := by decide +kernel

private def box27686_27_gram1719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1718_left.bind (run row27686Orientation.signs 32 0x862086b996b89675867597838273807360739843635287a185a1527143519541854197318621762184a08490213032109174978391838173a073807376539143615287a152a15471537152715431403198408230213084a787a3807387a2637275a182a1a471a37163714371a2718271327176517051873175317031))).map Grid.toRows)
private def box27686_27_gram1719_run0 : Option (Grid 12) := box27686_27_gram1719_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1719_run0_eq : (box27686_27_gram1718_left.bind (run row27686Orientation.signs 32 0x862086b996b89675867597838273807360739843635287a185a1527143519541854197318621762184a08490213032109174978391838173a073807376539143615287a152a15471537152715431403198408230213084a787a3807387a2637275a182a1a471a37163714371a2718271327176517051873175317031)) = box27686_27_gram1719_run0 := by decide +kernel

private def box27686_27_gram1719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1719_run0.bind (run row27686Orientation.signs 30 0x862086b996b89675867597838273807360739843635287a185a1527143519541854197318621762184a08490213032109174978391838173a0738073))).map Grid.toRows)
private def box27686_27_gram1719_run32 : Option (Grid 12) := box27686_27_gram1719_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1719_run32_eq : (box27686_27_gram1719_run0.bind (run row27686Orientation.signs 30 0x862086b996b89675867597838273807360739843635287a185a1527143519541854197318621762184a08490213032109174978391838173a0738073)) = box27686_27_gram1719_run32 := by decide +kernel

private theorem box27686_27_gram1719_run : box27686_27_gram1718_left.bind (run row27686Orientation.signs 62 0x862086b996b89675867597838273807360739843635287a185a1527143519541854197318621762184a08490213032109174978391838173a073807376539143615287a152a15471537152715431403198408230213084a787a3807387a2637275a182a1a471a37163714371a2718271327176517051873175317031) = box27686_27_gram1719_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x862086b996b89675867597838273807360739843635287a185a1527143519541854197318621762184a08490213032109174978391838173a073807376539143615287a152a15471537152715431403198408230213084a787a3807387a2637275a182a1a471a37163714371a2718271327176517051873175317031 box27686_27_gram1719_run0_eq (box27686_27_gram1719_run32_eq)

def box27686_27_gram1719 : Tree 12 := .close 62 0x862086b996b89675867597838273807360739843635287a185a1527143519541854197318621762184a08490213032109174978391838173a073807376539143615287a152a15471537152715431403198408230213084a787a3807387a2637275a182a1a471a37163714371a2718271327176517051873175317031
private theorem box27686_27_gram1719_checked : box27686_27_gram1719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1718_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1719_run (by decide +kernel)

private def box27686_27_gram1720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1718_right.bind (run row27686Orientation.signs 15 0xb39887a19840408184a08490984084a78173a073807387a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram1720_run0 : Option (Grid 12) := box27686_27_gram1720_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1720_run0_eq : (box27686_27_gram1718_right.bind (run row27686Orientation.signs 15 0xb39887a19840408184a08490984084a78173a073807387a175a1a471a371)) = box27686_27_gram1720_run0 := by decide +kernel

private theorem box27686_27_gram1720_run : box27686_27_gram1718_right.bind (run row27686Orientation.signs 15 0xb39887a19840408184a08490984084a78173a073807387a175a1a471a371) = box27686_27_gram1720_run0 :=
  box27686_27_gram1720_run0_eq

private def box27686_27_gram1720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1720_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram1720_left : Option (Grid 12) := box27686_27_gram1720_leftRows.map Grid.ofRows
private theorem box27686_27_gram1720_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1720_run0 0 0 3 7 (108856998027149) false = box27686_27_gram1720_left := by decide +kernel

private def box27686_27_gram1720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1720_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram1720_right : Option (Grid 12) := box27686_27_gram1720_rightRows.map Grid.ofRows
private theorem box27686_27_gram1720_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1720_run0 0 0 3 7 (108856998027149) true = box27686_27_gram1720_right := by decide +kernel

private def box27686_27_gram1721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1720_left.bind (run row27686Orientation.signs 32 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b1839173817387a1b398917481939783817387a1984021309174b7938193978352739173817387a1403184a084903270917497838173a0738073a371537143717031))).map Grid.toRows)
private def box27686_27_gram1721_run0 : Option (Grid 12) := box27686_27_gram1721_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1721_run0_eq : (box27686_27_gram1720_left.bind (run row27686Orientation.signs 32 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b1839173817387a1b398917481939783817387a1984021309174b7938193978352739173817387a1403184a084903270917497838173a0738073a371537143717031)) = box27686_27_gram1721_run0 := by decide +kernel

private def box27686_27_gram1721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1721_run0.bind (run row27686Orientation.signs 32 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b183))).map Grid.toRows)
private def box27686_27_gram1721_run32 : Option (Grid 12) := box27686_27_gram1721_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1721_run32_eq : (box27686_27_gram1721_run0.bind (run row27686Orientation.signs 32 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b183)) = box27686_27_gram1721_run32 := by decide +kernel

private def box27686_27_gram1721_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1721_run32.bind (run row27686Orientation.signs 14 0xb295b265b562b281957182719731873192a0a980b597b19752b69174))).map Grid.toRows)
private def box27686_27_gram1721_run64 : Option (Grid 12) := box27686_27_gram1721_run64Rows.map Grid.ofRows
private theorem box27686_27_gram1721_run64_eq : (box27686_27_gram1721_run32.bind (run row27686Orientation.signs 14 0xb295b265b562b281957182719731873192a0a980b597b19752b69174)) = box27686_27_gram1721_run64 := by decide +kernel

private theorem box27686_27_gram1721_run : box27686_27_gram1720_left.bind (run row27686Orientation.signs 78 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b1839173817387a1b398917481939783817387a1984021309174b7938193978352739173817387a1403184a084903270917497838173a0738073a371537143717031) = box27686_27_gram1721_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b1839173817387a1b398917481939783817387a1984021309174b7938193978352739173817387a1403184a084903270917497838173a0738073a371537143717031 box27686_27_gram1721_run0_eq (run_from_eq row27686Orientation.signs 32 14 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b183 box27686_27_gram1721_run32_eq (box27686_27_gram1721_run64_eq))

def box27686_27_gram1721 : Tree 12 := .close 78 0xb295b265b562b281957182719731873192a0a980b597b19752b69174819397838273917387a1b781b281a0819571973187319031a940b198b597b19791748193978382739173817387a1b7819571973187319174b19381939783b1839173817387a1b398917481939783817387a1984021309174b7938193978352739173817387a1403184a084903270917497838173a0738073a371537143717031
private theorem box27686_27_gram1721_checked : box27686_27_gram1721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1720_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1721_run (by decide +kernel)

private def box27686_27_gram1722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1720_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b8967561759571a2718621762198402130321061a591749783917381738073769287a19231a62184a092a082a09043615252a1a27152714031213043a7a983978391738173a0738073a371327197317031))).map Grid.toRows)
private def box27686_27_gram1722_run0 : Option (Grid 12) := box27686_27_gram1722_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1722_run0_eq : (box27686_27_gram1720_right.bind (run row27686Orientation.signs 32 0x862182a02130321086b996b8967561759571a2718621762198402130321061a591749783917381738073769287a19231a62184a092a082a09043615252a1a27152714031213043a7a983978391738173a0738073a371327197317031)) = box27686_27_gram1722_run0 := by decide +kernel

private def box27686_27_gram1722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1722_run0.bind (run row27686Orientation.signs 14 0x862182a02130321086b996b8967561759571a2718621762198402130))).map Grid.toRows)
private def box27686_27_gram1722_run32 : Option (Grid 12) := box27686_27_gram1722_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1722_run32_eq : (box27686_27_gram1722_run0.bind (run row27686Orientation.signs 14 0x862182a02130321086b996b8967561759571a2718621762198402130)) = box27686_27_gram1722_run32 := by decide +kernel

private theorem box27686_27_gram1722_run : box27686_27_gram1720_right.bind (run row27686Orientation.signs 46 0x862182a02130321086b996b8967561759571a2718621762198402130321061a591749783917381738073769287a19231a62184a092a082a09043615252a1a27152714031213043a7a983978391738173a0738073a371327197317031) = box27686_27_gram1722_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x862182a02130321086b996b8967561759571a2718621762198402130321061a591749783917381738073769287a19231a62184a092a082a09043615252a1a27152714031213043a7a983978391738173a0738073a371327197317031 box27686_27_gram1722_run0_eq (box27686_27_gram1722_run32_eq)

def box27686_27_gram1722 : Tree 12 := .close 46 0x862182a02130321086b996b8967561759571a2718621762198402130321061a591749783917381738073769287a19231a62184a092a082a09043615252a1a27152714031213043a7a983978391738173a0738073a371327197317031
private theorem box27686_27_gram1722_checked : box27686_27_gram1722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1720_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1722_run (by decide +kernel)

def box27686_27_gram1720 : Tree 12 := .split 15 0xb39887a19840408184a08490984084a78173a073807387a175a1a471a371 3 7 (108856998027149) box27686_27_gram1721 box27686_27_gram1722
private theorem box27686_27_gram1720_checked : box27686_27_gram1720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1718_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1720_run box27686_27_gram1720_left_eq box27686_27_gram1720_right_eq box27686_27_gram1721_checked box27686_27_gram1722_checked

def box27686_27_gram1718 : Tree 12 := .split 6 0x87a282a182a0a073a271a051 1 7 (-61789466856046) box27686_27_gram1719 box27686_27_gram1720
private theorem box27686_27_gram1718_checked : box27686_27_gram1718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1717_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1718_run box27686_27_gram1718_left_eq box27686_27_gram1718_right_eq box27686_27_gram1719_checked box27686_27_gram1720_checked

private def box27686_27_gram1723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1717_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_27_gram1723_run0 : Option (Grid 12) := box27686_27_gram1723_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1723_run0_eq : (box27686_27_gram1717_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_27_gram1723_run0 := by decide +kernel

private theorem box27686_27_gram1723_run : box27686_27_gram1717_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_27_gram1723_run0 :=
  box27686_27_gram1723_run0_eq

private def box27686_27_gram1723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1723_run0 0 0 1 7 (-61789466856046) false).map Grid.toRows)
private def box27686_27_gram1723_left : Option (Grid 12) := box27686_27_gram1723_leftRows.map Grid.ofRows
private theorem box27686_27_gram1723_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1723_run0 0 0 1 7 (-61789466856046) false = box27686_27_gram1723_left := by decide +kernel

private def box27686_27_gram1723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1723_run0 0 0 1 7 (-61789466856046) true).map Grid.toRows)
private def box27686_27_gram1723_right : Option (Grid 12) := box27686_27_gram1723_rightRows.map Grid.ofRows
private theorem box27686_27_gram1723_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1723_run0 0 0 1 7 (-61789466856046) true = box27686_27_gram1723_right := by decide +kernel

private def box27686_27_gram1724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1723_left.bind (run row27686Orientation.signs 32 0x86212130321086b996b89675617597838621762198a087a082a0a980a94095408073615287a195715471a2715271403198a087a0a940823021309173a073807375a1a471a371437132717651973175317031))).map Grid.toRows)
private def box27686_27_gram1724_run0 : Option (Grid 12) := box27686_27_gram1724_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1724_run0_eq : (box27686_27_gram1723_left.bind (run row27686Orientation.signs 32 0x86212130321086b996b89675617597838621762198a087a082a0a980a94095408073615287a195715471a2715271403198a087a0a940823021309173a073807375a1a471a371437132717651973175317031)) = box27686_27_gram1724_run0 := by decide +kernel

private def box27686_27_gram1724_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1724_run0.bind (run row27686Orientation.signs 9 0x86212130321086b996b89675617597838621))).map Grid.toRows)
private def box27686_27_gram1724_run32 : Option (Grid 12) := box27686_27_gram1724_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1724_run32_eq : (box27686_27_gram1724_run0.bind (run row27686Orientation.signs 9 0x86212130321086b996b89675617597838621)) = box27686_27_gram1724_run32 := by decide +kernel

private theorem box27686_27_gram1724_run : box27686_27_gram1723_left.bind (run row27686Orientation.signs 41 0x86212130321086b996b89675617597838621762198a087a082a0a980a94095408073615287a195715471a2715271403198a087a0a940823021309173a073807375a1a471a371437132717651973175317031) = box27686_27_gram1724_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86212130321086b996b89675617597838621762198a087a082a0a980a94095408073615287a195715471a2715271403198a087a0a940823021309173a073807375a1a471a371437132717651973175317031 box27686_27_gram1724_run0_eq (box27686_27_gram1724_run32_eq)

def box27686_27_gram1724 : Tree 12 := .close 41 0x86212130321086b996b89675617597838621762198a087a082a0a980a94095408073615287a195715471a2715271403198a087a0a940823021309173a073807375a1a471a371437132717651973175317031
private theorem box27686_27_gram1724_checked : box27686_27_gram1724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1723_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1724_run (by decide +kernel)

private def box27686_27_gram1725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1723_right.bind (run row27686Orientation.signs 14 0x32709830807387a170519541403143a787a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_27_gram1725_run0 : Option (Grid 12) := box27686_27_gram1725_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1725_run0_eq : (box27686_27_gram1723_right.bind (run row27686Orientation.signs 14 0x32709830807387a170519541403143a787a375a154a1a471a3717031)) = box27686_27_gram1725_run0 := by decide +kernel

private theorem box27686_27_gram1725_run : box27686_27_gram1723_right.bind (run row27686Orientation.signs 14 0x32709830807387a170519541403143a787a375a154a1a471a3717031) = box27686_27_gram1725_run0 :=
  box27686_27_gram1725_run0_eq

private def box27686_27_gram1725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1725_run0 0 0 3 7 (108856998027149) false).map Grid.toRows)
private def box27686_27_gram1725_left : Option (Grid 12) := box27686_27_gram1725_leftRows.map Grid.ofRows
private theorem box27686_27_gram1725_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1725_run0 0 0 3 7 (108856998027149) false = box27686_27_gram1725_left := by decide +kernel

private def box27686_27_gram1725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1725_run0 0 0 3 7 (108856998027149) true).map Grid.toRows)
private def box27686_27_gram1725_right : Option (Grid 12) := box27686_27_gram1725_rightRows.map Grid.ofRows
private theorem box27686_27_gram1725_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1725_run0 0 0 3 7 (108856998027149) true = box27686_27_gram1725_right := by decide +kernel

private def box27686_27_gram1726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1725_left.bind (run row27686Orientation.signs 32 0x409898b696758621762186b996b89675617598438621762184a082a061a5807376536372a62161a576536372a62176536372615252a19571a2712130849352739753765395439143327043a7a0736372a37153717031))).map Grid.toRows)
private def box27686_27_gram1726_run0 : Option (Grid 12) := box27686_27_gram1726_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1726_run0_eq : (box27686_27_gram1725_left.bind (run row27686Orientation.signs 32 0x409898b696758621762186b996b89675617598438621762184a082a061a5807376536372a62161a576536372a62176536372615252a19571a2712130849352739753765395439143327043a7a0736372a37153717031)) = box27686_27_gram1726_run0 := by decide +kernel

private def box27686_27_gram1726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1726_run0.bind (run row27686Orientation.signs 11 0x409898b696758621762186b996b89675617598438621))).map Grid.toRows)
private def box27686_27_gram1726_run32 : Option (Grid 12) := box27686_27_gram1726_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1726_run32_eq : (box27686_27_gram1726_run0.bind (run row27686Orientation.signs 11 0x409898b696758621762186b996b89675617598438621)) = box27686_27_gram1726_run32 := by decide +kernel

private theorem box27686_27_gram1726_run : box27686_27_gram1725_left.bind (run row27686Orientation.signs 43 0x409898b696758621762186b996b89675617598438621762184a082a061a5807376536372a62161a576536372a62176536372615252a19571a2712130849352739753765395439143327043a7a0736372a37153717031) = box27686_27_gram1726_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x409898b696758621762186b996b89675617598438621762184a082a061a5807376536372a62161a576536372a62176536372615252a19571a2712130849352739753765395439143327043a7a0736372a37153717031 box27686_27_gram1726_run0_eq (box27686_27_gram1726_run32_eq)

def box27686_27_gram1726 : Tree 12 := .close 43 0x409898b696758621762186b996b89675617598438621762184a082a061a5807376536372a62161a576536372a62176536372615252a19571a2712130849352739753765395439143327043a7a0736372a37153717031
private theorem box27686_27_gram1726_checked : box27686_27_gram1726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1725_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1726_run (by decide +kernel)

private def box27686_27_gram1727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1725_right.bind (run row27686Orientation.signs 32 0x108380a28162826182a086b996b896756175984380439571a2718621762184a082a021308193975376539843914380436372615252a1a27195415431403184a03270213043a784935273a0738073765391436372a3715371327175317031))).map Grid.toRows)
private def box27686_27_gram1727_run0 : Option (Grid 12) := box27686_27_gram1727_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1727_run0_eq : (box27686_27_gram1725_right.bind (run row27686Orientation.signs 32 0x108380a28162826182a086b996b896756175984380439571a2718621762184a082a021308193975376539843914380436372615252a1a27195415431403184a03270213043a784935273a0738073765391436372a3715371327175317031)) = box27686_27_gram1727_run0 := by decide +kernel

private def box27686_27_gram1727_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1727_run0.bind (run row27686Orientation.signs 15 0x108380a28162826182a086b996b896756175984380439571a27186217621))).map Grid.toRows)
private def box27686_27_gram1727_run32 : Option (Grid 12) := box27686_27_gram1727_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1727_run32_eq : (box27686_27_gram1727_run0.bind (run row27686Orientation.signs 15 0x108380a28162826182a086b996b896756175984380439571a27186217621)) = box27686_27_gram1727_run32 := by decide +kernel

private theorem box27686_27_gram1727_run : box27686_27_gram1725_right.bind (run row27686Orientation.signs 47 0x108380a28162826182a086b996b896756175984380439571a2718621762184a082a021308193975376539843914380436372615252a1a27195415431403184a03270213043a784935273a0738073765391436372a3715371327175317031) = box27686_27_gram1727_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x108380a28162826182a086b996b896756175984380439571a2718621762184a082a021308193975376539843914380436372615252a1a27195415431403184a03270213043a784935273a0738073765391436372a3715371327175317031 box27686_27_gram1727_run0_eq (box27686_27_gram1727_run32_eq)

def box27686_27_gram1727 : Tree 12 := .close 47 0x108380a28162826182a086b996b896756175984380439571a2718621762184a082a021308193975376539843914380436372615252a1a27195415431403184a03270213043a784935273a0738073765391436372a3715371327175317031
private theorem box27686_27_gram1727_checked : box27686_27_gram1727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1725_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1727_run (by decide +kernel)

def box27686_27_gram1725 : Tree 12 := .split 14 0x32709830807387a170519541403143a787a375a154a1a471a3717031 3 7 (108856998027149) box27686_27_gram1726 box27686_27_gram1727
private theorem box27686_27_gram1725_checked : box27686_27_gram1725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1723_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1725_run box27686_27_gram1725_left_eq box27686_27_gram1725_right_eq box27686_27_gram1726_checked box27686_27_gram1727_checked

def box27686_27_gram1723 : Tree 12 := .split 1 0xa051 1 7 (-61789466856046) box27686_27_gram1724 box27686_27_gram1725
private theorem box27686_27_gram1723_checked : box27686_27_gram1723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1717_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1723_run box27686_27_gram1723_left_eq box27686_27_gram1723_right_eq box27686_27_gram1724_checked box27686_27_gram1725_checked

def box27686_27_gram1717 : Tree 12 := .split 11 0x21303210213032102130a27380735073a37132717031 1 10 (107299416468302) box27686_27_gram1718 box27686_27_gram1723
theorem box27686_27_gram1717_checked : box27686_27_gram1717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1699_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1717_run box27686_27_gram1717_left_eq box27686_27_gram1717_right_eq box27686_27_gram1718_checked box27686_27_gram1723_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
