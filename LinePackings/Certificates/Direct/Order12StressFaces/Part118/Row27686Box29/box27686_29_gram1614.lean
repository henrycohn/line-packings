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
private def box27686_29_gram1614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1602_right.bind (run row27686Orientation.signs 3 0x978387a18173))).map Grid.toRows)
private def box27686_29_gram1614_run0 : Option (Grid 12) := box27686_29_gram1614_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1614_run0_eq : (box27686_29_gram1602_right.bind (run row27686Orientation.signs 3 0x978387a18173)) = box27686_29_gram1614_run0 := by decide +kernel

private theorem box27686_29_gram1614_run : box27686_29_gram1602_right.bind (run row27686Orientation.signs 3 0x978387a18173) = box27686_29_gram1614_run0 :=
  box27686_29_gram1614_run0_eq

private def box27686_29_gram1614_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1614_run0 0 0 1 7 (-40357871039510) false).map Grid.toRows)
private def box27686_29_gram1614_left : Option (Grid 12) := box27686_29_gram1614_leftRows.map Grid.ofRows
private theorem box27686_29_gram1614_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1614_run0 0 0 1 7 (-40357871039510) false = box27686_29_gram1614_left := by decide +kernel

private def box27686_29_gram1614_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1614_run0 0 0 1 7 (-40357871039510) true).map Grid.toRows)
private def box27686_29_gram1614_right : Option (Grid 12) := box27686_29_gram1614_rightRows.map Grid.ofRows
private theorem box27686_29_gram1614_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1614_run0 0 0 1 7 (-40357871039510) true = box27686_29_gram1614_right := by decide +kernel

private def box27686_29_gram1615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1614_left.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b7814081974187319174b793b19381939783b1839183817387a19840b398917484938193978381738073984387a184a140814371849084a743a79174817387a1a471a3717031))).map Grid.toRows)
private def box27686_29_gram1615_run0 : Option (Grid 12) := box27686_29_gram1615_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1615_run0_eq : (box27686_29_gram1614_left.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b7814081974187319174b793b19381939783b1839183817387a19840b398917484938193978381738073984387a184a140814371849084a743a79174817387a1a471a3717031)) = box27686_29_gram1615_run0 := by decide +kernel

private def box27686_29_gram1615_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1615_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b78140819741))).map Grid.toRows)
private def box27686_29_gram1615_run32 : Option (Grid 12) := box27686_29_gram1615_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1615_run32_eq : (box27686_29_gram1615_run0.bind (run row27686Orientation.signs 32 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b78140819741)) = box27686_29_gram1615_run32 := by decide +kernel

private def box27686_29_gram1615_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1615_run32.bind (run row27686Orientation.signs 12 0x80b990b88073b07287a1b781b28170818271874190318490))).map Grid.toRows)
private def box27686_29_gram1615_run64 : Option (Grid 12) := box27686_29_gram1615_run64Rows.map Grid.ofRows
private theorem box27686_29_gram1615_run64_eq : (box27686_29_gram1615_run32.bind (run row27686Orientation.signs 12 0x80b990b88073b07287a1b781b28170818271874190318490)) = box27686_29_gram1615_run64 := by decide +kernel

private theorem box27686_29_gram1615_run : box27686_29_gram1614_left.bind (run row27686Orientation.signs 76 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b7814081974187319174b793b19381939783b1839183817387a19840b398917484938193978381738073984387a184a140814371849084a743a79174817387a1a471a3717031) = box27686_29_gram1615_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b7814081974187319174b793b19381939783b1839183817387a19840b398917484938193978381738073984387a184a140814371849084a743a79174817387a1a471a3717031 box27686_29_gram1615_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b78140819741 box27686_29_gram1615_run32_eq (box27686_29_gram1615_run64_eq))

def box27686_29_gram1615 : Tree 12 := .close 76 0x80b990b88073b07287a1b781b281708182718741903184909840b1979174819397839183827381732173807387a1b78140818471974187319031849032709840b198b197917481939783b1839183817387a1b7814081974187319174b793b19381939783b1839183817387a19840b398917484938193978381738073984387a184a140814371849084a743a79174817387a1a471a3717031
private theorem box27686_29_gram1615_checked : box27686_29_gram1615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1614_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1615_run (by decide +kernel)

private def box27686_29_gram1616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1614_right.bind (run row27686Orientation.signs 4 0x76536372327075a1))).map Grid.toRows)
private def box27686_29_gram1616_run0 : Option (Grid 12) := box27686_29_gram1616_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1616_run0_eq : (box27686_29_gram1614_right.bind (run row27686Orientation.signs 4 0x76536372327075a1)) = box27686_29_gram1616_run0 := by decide +kernel

private theorem box27686_29_gram1616_run : box27686_29_gram1614_right.bind (run row27686Orientation.signs 4 0x76536372327075a1) = box27686_29_gram1616_run0 :=
  box27686_29_gram1616_run0_eq

private def box27686_29_gram1616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1616_run0 0 0 3 7 (97735383607242) false).map Grid.toRows)
private def box27686_29_gram1616_left : Option (Grid 12) := box27686_29_gram1616_leftRows.map Grid.ofRows
private theorem box27686_29_gram1616_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1616_run0 0 0 3 7 (97735383607242) false = box27686_29_gram1616_left := by decide +kernel

private def box27686_29_gram1616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1616_run0 0 0 3 7 (97735383607242) true).map Grid.toRows)
private def box27686_29_gram1616_right : Option (Grid 12) := box27686_29_gram1616_rightRows.map Grid.ofRows
private theorem box27686_29_gram1616_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1616_run0 0 0 3 7 (97735383607242) true = box27686_29_gram1616_right := by decide +kernel

private def box27686_29_gram1617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1616_left.bind (run row27686Orientation.signs 6 0x327076536372607253717031))).map Grid.toRows)
private def box27686_29_gram1617_run0 : Option (Grid 12) := box27686_29_gram1617_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1617_run0_eq : (box27686_29_gram1616_left.bind (run row27686Orientation.signs 6 0x327076536372607253717031)) = box27686_29_gram1617_run0 := by decide +kernel

private theorem box27686_29_gram1617_run : box27686_29_gram1616_left.bind (run row27686Orientation.signs 6 0x327076536372607253717031) = box27686_29_gram1617_run0 :=
  box27686_29_gram1617_run0_eq

private def box27686_29_gram1617_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1617_run0 0 0 1 10 (68702627149797) false).map Grid.toRows)
private def box27686_29_gram1617_left : Option (Grid 12) := box27686_29_gram1617_leftRows.map Grid.ofRows
private theorem box27686_29_gram1617_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1617_run0 0 0 1 10 (68702627149797) false = box27686_29_gram1617_left := by decide +kernel

private def box27686_29_gram1617_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1617_run0 0 0 1 10 (68702627149797) true).map Grid.toRows)
private def box27686_29_gram1617_right : Option (Grid 12) := box27686_29_gram1617_rightRows.map Grid.ofRows
private theorem box27686_29_gram1617_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1617_run0 0 0 1 10 (68702627149797) true = box27686_29_gram1617_right := by decide +kernel

private def box27686_29_gram1618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1617_left.bind (run row27686Orientation.signs 15 0x637060737632637076326370763284909830637561758173807387a175a1))).map Grid.toRows)
private def box27686_29_gram1618_run0 : Option (Grid 12) := box27686_29_gram1618_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1618_run0_eq : (box27686_29_gram1617_left.bind (run row27686Orientation.signs 15 0x637060737632637076326370763284909830637561758173807387a175a1)) = box27686_29_gram1618_run0 := by decide +kernel

private theorem box27686_29_gram1618_run : box27686_29_gram1617_left.bind (run row27686Orientation.signs 15 0x637060737632637076326370763284909830637561758173807387a175a1) = box27686_29_gram1618_run0 :=
  box27686_29_gram1618_run0_eq

private def box27686_29_gram1618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1618_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1618_left : Option (Grid 12) := box27686_29_gram1618_leftRows.map Grid.ofRows
private theorem box27686_29_gram1618_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1618_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1618_left := by decide +kernel

private def box27686_29_gram1618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1618_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1618_right : Option (Grid 12) := box27686_29_gram1618_rightRows.map Grid.ofRows
private theorem box27686_29_gram1618_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1618_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1618_right := by decide +kernel

private def box27686_29_gram1619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1618_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a1a4715471a37163717031))).map Grid.toRows)
private def box27686_29_gram1619_run0 : Option (Grid 12) := box27686_29_gram1619_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1619_run0_eq : (box27686_29_gram1618_left.bind (run row27686Orientation.signs 32 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a1a4715471a37163717031)) = box27686_29_gram1619_run0 := by decide +kernel

private def box27686_29_gram1619_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1619_run0.bind (run row27686Orientation.signs 2 0x86b996b8))).map Grid.toRows)
private def box27686_29_gram1619_run32 : Option (Grid 12) := box27686_29_gram1619_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1619_run32_eq : (box27686_29_gram1619_run0.bind (run row27686Orientation.signs 2 0x86b996b8)) = box27686_29_gram1619_run32 := by decide +kernel

private theorem box27686_29_gram1619_run : box27686_29_gram1618_left.bind (run row27686Orientation.signs 34 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a1a4715471a37163717031) = box27686_29_gram1619_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a1a4715471a37163717031 box27686_29_gram1619_run0_eq (box27686_29_gram1619_run32_eq)

def box27686_29_gram1619 : Tree 12 := .close 34 0x86b996b898b6867396539843763287a1847163715371437195416370327096b843a761759174978391838673817360736072763287a175a184a1a4715471a37163717031
private theorem box27686_29_gram1619_checked : box27686_29_gram1619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1618_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1619_run (by decide +kernel)

private def box27686_29_gram1620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1618_right.bind (run row27686Orientation.signs 32 0x768086b996b8608798b69675978386738073763287a195419831637096b863a886738173a6539143763287a1547163716370327043a7a6756175817360736072763287a175a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram1620_run0 : Option (Grid 12) := box27686_29_gram1620_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1620_run0_eq : (box27686_29_gram1618_right.bind (run row27686Orientation.signs 32 0x768086b996b8608798b69675978386738073763287a195419831637096b863a886738173a6539143763287a1547163716370327043a7a6756175817360736072763287a175a1a471a371637143717031)) = box27686_29_gram1620_run0 := by decide +kernel

private def box27686_29_gram1620_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1620_run0.bind (run row27686Orientation.signs 8 0x768086b996b8608798b6967597838673))).map Grid.toRows)
private def box27686_29_gram1620_run32 : Option (Grid 12) := box27686_29_gram1620_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1620_run32_eq : (box27686_29_gram1620_run0.bind (run row27686Orientation.signs 8 0x768086b996b8608798b6967597838673)) = box27686_29_gram1620_run32 := by decide +kernel

private theorem box27686_29_gram1620_run : box27686_29_gram1618_right.bind (run row27686Orientation.signs 40 0x768086b996b8608798b69675978386738073763287a195419831637096b863a886738173a6539143763287a1547163716370327043a7a6756175817360736072763287a175a1a471a371637143717031) = box27686_29_gram1620_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x768086b996b8608798b69675978386738073763287a195419831637096b863a886738173a6539143763287a1547163716370327043a7a6756175817360736072763287a175a1a471a371637143717031 box27686_29_gram1620_run0_eq (box27686_29_gram1620_run32_eq)

def box27686_29_gram1620 : Tree 12 := .close 40 0x768086b996b8608798b69675978386738073763287a195419831637096b863a886738173a6539143763287a1547163716370327043a7a6756175817360736072763287a175a1a471a371637143717031
private theorem box27686_29_gram1620_checked : box27686_29_gram1620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1618_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1620_run (by decide +kernel)

def box27686_29_gram1618 : Tree 12 := .split 15 0x637060737632637076326370763284909830637561758173807387a175a1 1 7 (-34842497851675) box27686_29_gram1619 box27686_29_gram1620
private theorem box27686_29_gram1618_checked : box27686_29_gram1618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1617_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1618_run box27686_29_gram1618_left_eq box27686_29_gram1618_right_eq box27686_29_gram1619_checked box27686_29_gram1620_checked

private def box27686_29_gram1621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1617_right.bind (run row27686Orientation.signs 23 0x637064a580736073a653763287a14051503163708173763287a16371537161758173507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1621_run0 : Option (Grid 12) := box27686_29_gram1621_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1621_run0_eq : (box27686_29_gram1617_right.bind (run row27686Orientation.signs 23 0x637064a580736073a653763287a14051503163708173763287a16371537161758173507387a175a154a1a471a371)) = box27686_29_gram1621_run0 := by decide +kernel

private theorem box27686_29_gram1621_run : box27686_29_gram1617_right.bind (run row27686Orientation.signs 23 0x637064a580736073a653763287a14051503163708173763287a16371537161758173507387a175a154a1a471a371) = box27686_29_gram1621_run0 :=
  box27686_29_gram1621_run0_eq

private def box27686_29_gram1621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1621_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1621_left : Option (Grid 12) := box27686_29_gram1621_leftRows.map Grid.ofRows
private theorem box27686_29_gram1621_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1621_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1621_left := by decide +kernel

private def box27686_29_gram1621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1621_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1621_right : Option (Grid 12) := box27686_29_gram1621_rightRows.map Grid.ofRows
private theorem box27686_29_gram1621_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1621_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1621_right := by decide +kernel

private def box27686_29_gram1622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1621_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867397539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a4715471637153714371703184909830))).map Grid.toRows)
private def box27686_29_gram1622_run0 : Option (Grid 12) := box27686_29_gram1622_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1622_run0_eq : (box27686_29_gram1621_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759783867397539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a4715471637153714371703184909830)) = box27686_29_gram1622_run0 := by decide +kernel

private def box27686_29_gram1622_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1622_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967597838673975398437632))).map Grid.toRows)
private def box27686_29_gram1622_run32 : Option (Grid 12) := box27686_29_gram1622_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1622_run32_eq : (box27686_29_gram1622_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967597838673975398437632)) = box27686_29_gram1622_run32 := by decide +kernel

private theorem box27686_29_gram1622_run : box27686_29_gram1621_left.bind (run row27686Orientation.signs 41 0x86b996b898b696759783867397539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a4715471637153714371703184909830) = box27686_29_gram1622_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b696759783867397539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a4715471637153714371703184909830 box27686_29_gram1622_run0_eq (box27686_29_gram1622_run32_eq)

def box27686_29_gram1622 : Tree 12 := .close 41 0x86b996b898b696759783867397539843763287a1847163715371437195416370327096b843a76175608491749783918386738173807364536072763287a175a184a1a4715471637153714371703184909830
private theorem box27686_29_gram1622_checked : box27686_29_gram1622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1621_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1622_run (by decide +kernel)

private def box27686_29_gram1623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1621_right.bind (run row27686Orientation.signs 26 0x86b996b898b6967186717621983096b861759783867321738073763287a16371637032709830617581736072763287a175a17031))).map Grid.toRows)
private def box27686_29_gram1623_run0 : Option (Grid 12) := box27686_29_gram1623_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1623_run0_eq : (box27686_29_gram1621_right.bind (run row27686Orientation.signs 26 0x86b996b898b6967186717621983096b861759783867321738073763287a16371637032709830617581736072763287a175a17031)) = box27686_29_gram1623_run0 := by decide +kernel

private theorem box27686_29_gram1623_run : box27686_29_gram1621_right.bind (run row27686Orientation.signs 26 0x86b996b898b6967186717621983096b861759783867321738073763287a16371637032709830617581736072763287a175a17031) = box27686_29_gram1623_run0 :=
  box27686_29_gram1623_run0_eq

def box27686_29_gram1623 : Tree 12 := .close 26 0x86b996b898b6967186717621983096b861759783867321738073763287a16371637032709830617581736072763287a175a17031
private theorem box27686_29_gram1623_checked : box27686_29_gram1623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1621_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1623_run (by decide +kernel)

def box27686_29_gram1621 : Tree 12 := .split 23 0x637064a580736073a653763287a14051503163708173763287a16371537161758173507387a175a154a1a471a371 1 7 (-34842497851675) box27686_29_gram1622 box27686_29_gram1623
private theorem box27686_29_gram1621_checked : box27686_29_gram1621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1617_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1621_run box27686_29_gram1621_left_eq box27686_29_gram1621_right_eq box27686_29_gram1622_checked box27686_29_gram1623_checked

def box27686_29_gram1617 : Tree 12 := .split 6 0x327076536372607253717031 1 10 (68702627149797) box27686_29_gram1618 box27686_29_gram1621
private theorem box27686_29_gram1617_checked : box27686_29_gram1617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1616_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1617_run box27686_29_gram1617_left_eq box27686_29_gram1617_right_eq box27686_29_gram1618_checked box27686_29_gram1621_checked

private def box27686_29_gram1624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1616_right.bind (run row27686Orientation.signs 7 0x2173327076536372607253717031))).map Grid.toRows)
private def box27686_29_gram1624_run0 : Option (Grid 12) := box27686_29_gram1624_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1624_run0_eq : (box27686_29_gram1616_right.bind (run row27686Orientation.signs 7 0x2173327076536372607253717031)) = box27686_29_gram1624_run0 := by decide +kernel

private theorem box27686_29_gram1624_run : box27686_29_gram1616_right.bind (run row27686Orientation.signs 7 0x2173327076536372607253717031) = box27686_29_gram1624_run0 :=
  box27686_29_gram1624_run0_eq

private def box27686_29_gram1624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1624_run0 0 0 1 10 (68702627149797) false).map Grid.toRows)
private def box27686_29_gram1624_left : Option (Grid 12) := box27686_29_gram1624_leftRows.map Grid.ofRows
private theorem box27686_29_gram1624_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1624_run0 0 0 1 10 (68702627149797) false = box27686_29_gram1624_left := by decide +kernel

private def box27686_29_gram1624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1624_run0 0 0 1 10 (68702627149797) true).map Grid.toRows)
private def box27686_29_gram1624_right : Option (Grid 12) := box27686_29_gram1624_rightRows.map Grid.ofRows
private theorem box27686_29_gram1624_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1624_run0 0 0 1 10 (68702627149797) true = box27686_29_gram1624_right := by decide +kernel

private def box27686_29_gram1625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1624_left.bind (run row27686Orientation.signs 32 0x92a08490b1806370b098b197763282a1b781a0819831b1806370b098b1939783918381736073763287a1a97163719830b3a8b0a843a76175a983b78397838173a073807387a175a1a471a371a271))).map Grid.toRows)
private def box27686_29_gram1625_run0 : Option (Grid 12) := box27686_29_gram1625_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1625_run0_eq : (box27686_29_gram1624_left.bind (run row27686Orientation.signs 32 0x92a08490b1806370b098b197763282a1b781a0819831b1806370b098b1939783918381736073763287a1a97163719830b3a8b0a843a76175a983b78397838173a073807387a175a1a471a371a271)) = box27686_29_gram1625_run0 := by decide +kernel

private def box27686_29_gram1625_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1625_run0.bind (run row27686Orientation.signs 7 0x92a08490b1806370b098b1977632))).map Grid.toRows)
private def box27686_29_gram1625_run32 : Option (Grid 12) := box27686_29_gram1625_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1625_run32_eq : (box27686_29_gram1625_run0.bind (run row27686Orientation.signs 7 0x92a08490b1806370b098b1977632)) = box27686_29_gram1625_run32 := by decide +kernel

private theorem box27686_29_gram1625_run : box27686_29_gram1624_left.bind (run row27686Orientation.signs 39 0x92a08490b1806370b098b197763282a1b781a0819831b1806370b098b1939783918381736073763287a1a97163719830b3a8b0a843a76175a983b78397838173a073807387a175a1a471a371a271) = box27686_29_gram1625_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x92a08490b1806370b098b197763282a1b781a0819831b1806370b098b1939783918381736073763287a1a97163719830b3a8b0a843a76175a983b78397838173a073807387a175a1a471a371a271 box27686_29_gram1625_run0_eq (box27686_29_gram1625_run32_eq)

private def box27686_29_gram1625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1625_run32 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1625_left : Option (Grid 12) := box27686_29_gram1625_leftRows.map Grid.ofRows
private theorem box27686_29_gram1625_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1625_run32 0 0 1 7 (-34842497851675) false = box27686_29_gram1625_left := by decide +kernel

private def box27686_29_gram1625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1625_run32 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1625_right : Option (Grid 12) := box27686_29_gram1625_rightRows.map Grid.ofRows
private theorem box27686_29_gram1625_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1625_run32 0 0 1 7 (-34842497851675) true = box27686_29_gram1625_right := by decide +kernel

private def box27686_29_gram1626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1625_left.bind (run row27686Orientation.signs 32 0x409898b68493867396539843763287a184716371537143719541903140316370327096b843a761756084917497839183867381738073645364726072763287a175a184a154a142a1a47154716371537143717031))).map Grid.toRows)
private def box27686_29_gram1626_run0 : Option (Grid 12) := box27686_29_gram1626_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1626_run0_eq : (box27686_29_gram1625_left.bind (run row27686Orientation.signs 32 0x409898b68493867396539843763287a184716371537143719541903140316370327096b843a761756084917497839183867381738073645364726072763287a175a184a154a142a1a47154716371537143717031)) = box27686_29_gram1626_run0 := by decide +kernel

private def box27686_29_gram1626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1626_run0.bind (run row27686Orientation.signs 10 0x409898b68493867396539843763287a184716371))).map Grid.toRows)
private def box27686_29_gram1626_run32 : Option (Grid 12) := box27686_29_gram1626_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1626_run32_eq : (box27686_29_gram1626_run0.bind (run row27686Orientation.signs 10 0x409898b68493867396539843763287a184716371)) = box27686_29_gram1626_run32 := by decide +kernel

private theorem box27686_29_gram1626_run : box27686_29_gram1625_left.bind (run row27686Orientation.signs 42 0x409898b68493867396539843763287a184716371537143719541903140316370327096b843a761756084917497839183867381738073645364726072763287a175a184a154a142a1a47154716371537143717031) = box27686_29_gram1626_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x409898b68493867396539843763287a184716371537143719541903140316370327096b843a761756084917497839183867381738073645364726072763287a175a184a154a142a1a47154716371537143717031 box27686_29_gram1626_run0_eq (box27686_29_gram1626_run32_eq)

def box27686_29_gram1626 : Tree 12 := .close 42 0x409898b68493867396539843763287a184716371537143719541903140316370327096b843a761756084917497839183867381738073645364726072763287a175a184a154a142a1a47154716371537143717031
private theorem box27686_29_gram1626_checked : box27686_29_gram1626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1625_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1626_run (by decide +kernel)

private def box27686_29_gram1627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1625_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b197b176b175617597839143b792763287a1b781b281637192a021a06370327043a7b297b197b1756175a983978382738173a07380739143904387a175a1b781a971a471a3714371a2717031))).map Grid.toRows)
private def box27686_29_gram1627_run0 : Option (Grid 12) := box27686_29_gram1627_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1627_run0_eq : (box27686_29_gram1625_right.bind (run row27686Orientation.signs 32 0x90b8b072b781b281b197b176b175617597839143b792763287a1b781b281637192a021a06370327043a7b297b197b1756175a983978382738173a07380739143904387a175a1b781a971a471a3714371a2717031)) = box27686_29_gram1627_run0 := by decide +kernel

private def box27686_29_gram1627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1627_run0.bind (run row27686Orientation.signs 10 0x90b8b072b781b281b197b176b175617597839143))).map Grid.toRows)
private def box27686_29_gram1627_run32 : Option (Grid 12) := box27686_29_gram1627_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1627_run32_eq : (box27686_29_gram1627_run0.bind (run row27686Orientation.signs 10 0x90b8b072b781b281b197b176b175617597839143)) = box27686_29_gram1627_run32 := by decide +kernel

private theorem box27686_29_gram1627_run : box27686_29_gram1625_right.bind (run row27686Orientation.signs 42 0x90b8b072b781b281b197b176b175617597839143b792763287a1b781b281637192a021a06370327043a7b297b197b1756175a983978382738173a07380739143904387a175a1b781a971a471a3714371a2717031) = box27686_29_gram1627_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x90b8b072b781b281b197b176b175617597839143b792763287a1b781b281637192a021a06370327043a7b297b197b1756175a983978382738173a07380739143904387a175a1b781a971a471a3714371a2717031 box27686_29_gram1627_run0_eq (box27686_29_gram1627_run32_eq)

def box27686_29_gram1627 : Tree 12 := .close 42 0x90b8b072b781b281b197b176b175617597839143b792763287a1b781b281637192a021a06370327043a7b297b197b1756175a983978382738173a07380739143904387a175a1b781a971a471a3714371a2717031
private theorem box27686_29_gram1627_checked : box27686_29_gram1627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1625_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1627_run (by decide +kernel)

def box27686_29_gram1625 : Tree 12 := .split 39 0x92a08490b1806370b098b197763282a1b781a0819831b1806370b098b1939783918381736073763287a1a97163719830b3a8b0a843a76175a983b78397838173a073807387a175a1a471a371a271 1 7 (-34842497851675) box27686_29_gram1626 box27686_29_gram1627
private theorem box27686_29_gram1625_checked : box27686_29_gram1625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1624_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1625_run box27686_29_gram1625_left_eq box27686_29_gram1625_right_eq box27686_29_gram1626_checked box27686_29_gram1627_checked

private def box27686_29_gram1628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1624_right.bind (run row27686Orientation.signs 20 0x8490637061a581736073a65376326370983076326371405161758073507387a175a154a1a471a371))).map Grid.toRows)
private def box27686_29_gram1628_run0 : Option (Grid 12) := box27686_29_gram1628_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1628_run0_eq : (box27686_29_gram1624_right.bind (run row27686Orientation.signs 20 0x8490637061a581736073a65376326370983076326371405161758073507387a175a154a1a471a371)) = box27686_29_gram1628_run0 := by decide +kernel

private theorem box27686_29_gram1628_run : box27686_29_gram1624_right.bind (run row27686Orientation.signs 20 0x8490637061a581736073a65376326370983076326371405161758073507387a175a154a1a471a371) = box27686_29_gram1628_run0 :=
  box27686_29_gram1628_run0_eq

private def box27686_29_gram1628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1628_run0 0 0 1 7 (-34842497851675) false).map Grid.toRows)
private def box27686_29_gram1628_left : Option (Grid 12) := box27686_29_gram1628_leftRows.map Grid.ofRows
private theorem box27686_29_gram1628_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1628_run0 0 0 1 7 (-34842497851675) false = box27686_29_gram1628_left := by decide +kernel

private def box27686_29_gram1628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1628_run0 0 0 1 7 (-34842497851675) true).map Grid.toRows)
private def box27686_29_gram1628_right : Option (Grid 12) := box27686_29_gram1628_rightRows.map Grid.ofRows
private theorem box27686_29_gram1628_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1628_run0 0 0 1 7 (-34842497851675) true = box27686_29_gram1628_right := by decide +kernel

private def box27686_29_gram1629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1628_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031))).map Grid.toRows)
private def box27686_29_gram1629_run0 : Option (Grid 12) := box27686_29_gram1629_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1629_run0_eq : (box27686_29_gram1628_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031)) = box27686_29_gram1629_run0 := by decide +kernel

private def box27686_29_gram1629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1629_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69675978386739753984387a1847163715371))).map Grid.toRows)
private def box27686_29_gram1629_run32 : Option (Grid 12) := box27686_29_gram1629_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1629_run32_eq : (box27686_29_gram1629_run0.bind (run row27686Orientation.signs 12 0x86b996b898b69675978386739753984387a1847163715371)) = box27686_29_gram1629_run32 := by decide +kernel

private theorem box27686_29_gram1629_run : box27686_29_gram1628_left.bind (run row27686Orientation.signs 44 0x86b996b898b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031) = box27686_29_gram1629_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x86b996b898b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031 box27686_29_gram1629_run0_eq (box27686_29_gram1629_run32_eq)

def box27686_29_gram1629 : Tree 12 := .close 44 0x86b996b898b69675978386739753984387a184716371537143719541762121a0637096b843a76175608491749783918386738173a0738073645364726072763287a175a184a142a1a4715471a371637153714371a2717031
private theorem box27686_29_gram1629_checked : box27686_29_gram1629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1628_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1629_run (by decide +kernel)

private def box27686_29_gram1630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1628_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758671957176216370983096b861759783867381732173807391439043763287a1637163703270983043a7617581738073607390436072763287a175a1a371637143717031))).map Grid.toRows)
private def box27686_29_gram1630_run0 : Option (Grid 12) := box27686_29_gram1630_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1630_run0_eq : (box27686_29_gram1628_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696758671957176216370983096b861759783867381732173807391439043763287a1637163703270983043a7617581738073607390436072763287a175a1a371637143717031)) = box27686_29_gram1630_run0 := by decide +kernel

private def box27686_29_gram1630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1630_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586719571))).map Grid.toRows)
private def box27686_29_gram1630_run32 : Option (Grid 12) := box27686_29_gram1630_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1630_run32_eq : (box27686_29_gram1630_run0.bind (run row27686Orientation.signs 7 0x63b996b8b39898b6967586719571)) = box27686_29_gram1630_run32 := by decide +kernel

private theorem box27686_29_gram1630_run : box27686_29_gram1628_right.bind (run row27686Orientation.signs 39 0x63b996b8b39898b696758671957176216370983096b861759783867381732173807391439043763287a1637163703270983043a7617581738073607390436072763287a175a1a371637143717031) = box27686_29_gram1630_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b996b8b39898b696758671957176216370983096b861759783867381732173807391439043763287a1637163703270983043a7617581738073607390436072763287a175a1a371637143717031 box27686_29_gram1630_run0_eq (box27686_29_gram1630_run32_eq)

def box27686_29_gram1630 : Tree 12 := .close 39 0x63b996b8b39898b696758671957176216370983096b861759783867381732173807391439043763287a1637163703270983043a7617581738073607390436072763287a175a1a371637143717031
private theorem box27686_29_gram1630_checked : box27686_29_gram1630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1628_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1630_run (by decide +kernel)

def box27686_29_gram1628 : Tree 12 := .split 20 0x8490637061a581736073a65376326370983076326371405161758073507387a175a154a1a471a371 1 7 (-34842497851675) box27686_29_gram1629 box27686_29_gram1630
private theorem box27686_29_gram1628_checked : box27686_29_gram1628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1624_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1628_run box27686_29_gram1628_left_eq box27686_29_gram1628_right_eq box27686_29_gram1629_checked box27686_29_gram1630_checked

def box27686_29_gram1624 : Tree 12 := .split 7 0x2173327076536372607253717031 1 10 (68702627149797) box27686_29_gram1625 box27686_29_gram1628
private theorem box27686_29_gram1624_checked : box27686_29_gram1624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1616_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1624_run box27686_29_gram1624_left_eq box27686_29_gram1624_right_eq box27686_29_gram1625_checked box27686_29_gram1628_checked

def box27686_29_gram1616 : Tree 12 := .split 4 0x76536372327075a1 3 7 (97735383607242) box27686_29_gram1617 box27686_29_gram1624
private theorem box27686_29_gram1616_checked : box27686_29_gram1616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1614_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1616_run box27686_29_gram1616_left_eq box27686_29_gram1616_right_eq box27686_29_gram1617_checked box27686_29_gram1624_checked

def box27686_29_gram1614 : Tree 12 := .split 3 0x978387a18173 1 7 (-40357871039510) box27686_29_gram1615 box27686_29_gram1616
theorem box27686_29_gram1614_checked : box27686_29_gram1614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1602_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1614_run box27686_29_gram1614_left_eq box27686_29_gram1614_right_eq box27686_29_gram1615_checked box27686_29_gram1616_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
