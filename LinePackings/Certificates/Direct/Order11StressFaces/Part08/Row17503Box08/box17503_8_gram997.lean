module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_8_gram997_run : box17503_8_gram996_left.bind (run row17503Orientation.signs 0 0x0) = box17503_8_gram996_left :=
  run_from_zero row17503Orientation.signs 0 box17503_8_gram996_left

private def box17503_8_gram997_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram996_left 0 0 8 10 (-84480884863233) false).map Grid.toRows)
private def box17503_8_gram997_left : Option (Grid 11) := box17503_8_gram997_leftRows.map Grid.ofRows
private theorem box17503_8_gram997_left_eq : splitChild? row17503Orientation.signs box17503_8_gram996_left 0 0 8 10 (-84480884863233) false = box17503_8_gram997_left := by decide +kernel

private def box17503_8_gram997_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram996_left 0 0 8 10 (-84480884863233) true).map Grid.toRows)
private def box17503_8_gram997_right : Option (Grid 11) := box17503_8_gram997_rightRows.map Grid.ofRows
private theorem box17503_8_gram997_right_eq : splitChild? row17503Orientation.signs box17503_8_gram996_left 0 0 8 10 (-84480884863233) true = box17503_8_gram997_right := by decide +kernel

private def box17503_8_gram998_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram997_left.bind (run row17503Orientation.signs 7 0x745175a154a175a853a851a884a1))).map Grid.toRows)
private def box17503_8_gram998_run0 : Option (Grid 11) := box17503_8_gram998_run0Rows.map Grid.ofRows
private theorem box17503_8_gram998_run0_eq : (box17503_8_gram997_left.bind (run row17503Orientation.signs 7 0x745175a154a175a853a851a884a1)) = box17503_8_gram998_run0 := by decide +kernel

private theorem box17503_8_gram998_run : box17503_8_gram997_left.bind (run row17503Orientation.signs 7 0x745175a154a175a853a851a884a1) = box17503_8_gram998_run0 :=
  box17503_8_gram998_run0_eq

private def box17503_8_gram998_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram998_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram998_left : Option (Grid 11) := box17503_8_gram998_leftRows.map Grid.ofRows
private theorem box17503_8_gram998_left_eq : splitChild? row17503Orientation.signs box17503_8_gram998_run0 0 0 1 8 (185849149819938) false = box17503_8_gram998_left := by decide +kernel

private def box17503_8_gram998_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram998_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram998_right : Option (Grid 11) := box17503_8_gram998_rightRows.map Grid.ofRows
private theorem box17503_8_gram998_right_eq : splitChild? row17503Orientation.signs box17503_8_gram998_run0 0 0 1 8 (185849149819938) true = box17503_8_gram998_right := by decide +kernel

private def box17503_8_gram999_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram998_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a285938182a091a875a14381a081a25151a89184a08384a1a3818031))).map Grid.toRows)
private def box17503_8_gram999_run0 : Option (Grid 11) := box17503_8_gram999_run0Rows.map Grid.ofRows
private theorem box17503_8_gram999_run0_eq : (box17503_8_gram998_left.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a285938182a091a875a14381a081a25151a89184a08384a1a3818031)) = box17503_8_gram999_run0 := by decide +kernel

private def box17503_8_gram999_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram999_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a285938182a091a875a14381))).map Grid.toRows)
private def box17503_8_gram999_run8 : Option (Grid 11) := box17503_8_gram999_run8Rows.map Grid.ofRows
private theorem box17503_8_gram999_run8_eq : (box17503_8_gram999_run0.bind (run row17503Orientation.signs 8 0x725121a0a28582a0a285938182a091a875a14381)) = box17503_8_gram999_run8 := by decide +kernel

private def box17503_8_gram999_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram999_run8.bind (run row17503Orientation.signs 2 0x725121a0))).map Grid.toRows)
private def box17503_8_gram999_run16 : Option (Grid 11) := box17503_8_gram999_run16Rows.map Grid.ofRows
private theorem box17503_8_gram999_run16_eq : (box17503_8_gram999_run8.bind (run row17503Orientation.signs 2 0x725121a0)) = box17503_8_gram999_run16 := by decide +kernel

private theorem box17503_8_gram999_run : box17503_8_gram998_left.bind (run row17503Orientation.signs 18 0x725121a0a28582a0a285938182a091a875a14381a081a25151a89184a08384a1a3818031) = box17503_8_gram999_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x725121a0a28582a0a285938182a091a875a14381a081a25151a89184a08384a1a3818031 box17503_8_gram999_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x725121a0a28582a0a285938182a091a875a14381 box17503_8_gram999_run8_eq (box17503_8_gram999_run16_eq))

private def box17503_8_gram999_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram999_run16 0 0 1 10 (103415157306745) false).map Grid.toRows)
private def box17503_8_gram999_left : Option (Grid 11) := box17503_8_gram999_leftRows.map Grid.ofRows
private theorem box17503_8_gram999_left_eq : splitChild? row17503Orientation.signs box17503_8_gram999_run16 0 0 1 10 (103415157306745) false = box17503_8_gram999_left := by decide +kernel

private def box17503_8_gram999_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram999_run16 0 0 1 10 (103415157306745) true).map Grid.toRows)
private def box17503_8_gram999_right : Option (Grid 11) := box17503_8_gram999_rightRows.map Grid.ofRows
private theorem box17503_8_gram999_right_eq : splitChild? row17503Orientation.signs box17503_8_gram999_run16 0 0 1 10 (103415157306745) true = box17503_8_gram999_right := by decide +kernel

private def box17503_8_gram1000_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram999_left.bind (run row17503Orientation.signs 7 0xa21021a99276918497a184a1a941))).map Grid.toRows)
private def box17503_8_gram1000_run0 : Option (Grid 11) := box17503_8_gram1000_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1000_run0_eq : (box17503_8_gram999_left.bind (run row17503Orientation.signs 7 0xa21021a99276918497a184a1a941)) = box17503_8_gram1000_run0 := by decide +kernel

private theorem box17503_8_gram1000_run : box17503_8_gram999_left.bind (run row17503Orientation.signs 7 0xa21021a99276918497a184a1a941) = box17503_8_gram1000_run0 :=
  box17503_8_gram1000_run0_eq

def box17503_8_gram1000 : Tree 11 := .close 7 0xa21021a99276918497a184a1a941
private theorem box17503_8_gram1000_checked : box17503_8_gram1000.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram999_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1000_run (by decide +kernel)

private def box17503_8_gram1001_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram999_right.bind (run row17503Orientation.signs 8 0x512021a951a850a892769184a94397a184a1a381a081a941))).map Grid.toRows)
private def box17503_8_gram1001_run0 : Option (Grid 11) := box17503_8_gram1001_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1001_run0_eq : (box17503_8_gram999_right.bind (run row17503Orientation.signs 8 0x512021a951a850a892769184a94397a184a1a381a081a941)) = box17503_8_gram1001_run0 := by decide +kernel

private def box17503_8_gram1001_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1001_run0.bind (run row17503Orientation.signs 4 0x512021a951a850a8))).map Grid.toRows)
private def box17503_8_gram1001_run8 : Option (Grid 11) := box17503_8_gram1001_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1001_run8_eq : (box17503_8_gram1001_run0.bind (run row17503Orientation.signs 4 0x512021a951a850a8)) = box17503_8_gram1001_run8 := by decide +kernel

private theorem box17503_8_gram1001_run : box17503_8_gram999_right.bind (run row17503Orientation.signs 12 0x512021a951a850a892769184a94397a184a1a381a081a941) = box17503_8_gram1001_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512021a951a850a892769184a94397a184a1a381a081a941 box17503_8_gram1001_run0_eq (box17503_8_gram1001_run8_eq)

def box17503_8_gram1001 : Tree 11 := .close 12 0x512021a951a850a892769184a94397a184a1a381a081a941
private theorem box17503_8_gram1001_checked : box17503_8_gram1001.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram999_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1001_run (by decide +kernel)

def box17503_8_gram999 : Tree 11 := .split 18 0x725121a0a28582a0a285938182a091a875a14381a081a25151a89184a08384a1a3818031 1 10 (103415157306745) box17503_8_gram1000 box17503_8_gram1001
private theorem box17503_8_gram999_checked : box17503_8_gram999.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram998_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram999_run box17503_8_gram999_left_eq box17503_8_gram999_right_eq box17503_8_gram1000_checked box17503_8_gram1001_checked

private def box17503_8_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram998_right.bind (run row17503Orientation.signs 8 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a851a8504384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1002_run0 : Option (Grid 11) := box17503_8_gram1002_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1002_run0_eq : (box17503_8_gram998_right.bind (run row17503Orientation.signs 8 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a851a8504384a140a1a3814381a0818031)) = box17503_8_gram1002_run0 := by decide +kernel

private def box17503_8_gram1002_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1002_run0.bind (run row17503Orientation.signs 8 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a8))).map Grid.toRows)
private def box17503_8_gram1002_run8 : Option (Grid 11) := box17503_8_gram1002_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1002_run8_eq : (box17503_8_gram1002_run0.bind (run row17503Orientation.signs 8 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a8)) = box17503_8_gram1002_run8 := by decide +kernel

private def box17503_8_gram1002_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1002_run8.bind (run row17503Orientation.signs 8 0xa251215051a850a85198a041403195a8))).map Grid.toRows)
private def box17503_8_gram1002_run16 : Option (Grid 11) := box17503_8_gram1002_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1002_run16_eq : (box17503_8_gram1002_run8.bind (run row17503Orientation.signs 8 0xa251215051a850a85198a041403195a8)) = box17503_8_gram1002_run16 := by decide +kernel

private theorem box17503_8_gram1002_run : box17503_8_gram998_right.bind (run row17503Orientation.signs 24 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a851a8504384a140a1a3814381a0818031) = box17503_8_gram1002_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a851a8504384a140a1a3814381a0818031 box17503_8_gram1002_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a8 box17503_8_gram1002_run8_eq (box17503_8_gram1002_run16_eq))

private def box17503_8_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1002_run16 0 0 1 10 (103415157306745) false).map Grid.toRows)
private def box17503_8_gram1002_left : Option (Grid 11) := box17503_8_gram1002_leftRows.map Grid.ofRows
private theorem box17503_8_gram1002_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1002_run16 0 0 1 10 (103415157306745) false = box17503_8_gram1002_left := by decide +kernel

private def box17503_8_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1002_run16 0 0 1 10 (103415157306745) true).map Grid.toRows)
private def box17503_8_gram1002_right : Option (Grid 11) := box17503_8_gram1002_rightRows.map Grid.ofRows
private theorem box17503_8_gram1002_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1002_run16 0 0 1 10 (103415157306745) true = box17503_8_gram1002_right := by decide +kernel

private def box17503_8_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1002_left.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a184a174a154a1a381a081a251a94121a0))).map Grid.toRows)
private def box17503_8_gram1003_run0 : Option (Grid 11) := box17503_8_gram1003_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1003_run0_eq : (box17503_8_gram1002_left.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a184a174a154a1a381a081a251a94121a0)) = box17503_8_gram1003_run0 := by decide +kernel

private def box17503_8_gram1003_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1003_run0.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a1))).map Grid.toRows)
private def box17503_8_gram1003_run8 : Option (Grid 11) := box17503_8_gram1003_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1003_run8_eq : (box17503_8_gram1003_run0.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a1)) = box17503_8_gram1003_run8 := by decide +kernel

private def box17503_8_gram1003_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1003_run8.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a25172514251))).map Grid.toRows)
private def box17503_8_gram1003_run16 : Option (Grid 11) := box17503_8_gram1003_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1003_run16_eq : (box17503_8_gram1003_run8.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a25172514251)) = box17503_8_gram1003_run16 := by decide +kernel

private def box17503_8_gram1003_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1003_run16.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a03210))).map Grid.toRows)
private def box17503_8_gram1003_run24 : Option (Grid 11) := box17503_8_gram1003_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1003_run24_eq : (box17503_8_gram1003_run16.bind (run row17503Orientation.signs 8 0x829482548493429382434392934292a142a1a25121a03210)) = box17503_8_gram1003_run24 := by decide +kernel

private def box17503_8_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1003_run24.bind (run row17503Orientation.signs 4 0x8294825484934293))).map Grid.toRows)
private def box17503_8_gram1003_run32 : Option (Grid 11) := box17503_8_gram1003_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1003_run32_eq : (box17503_8_gram1003_run24.bind (run row17503Orientation.signs 4 0x8294825484934293)) = box17503_8_gram1003_run32 := by decide +kernel

private theorem box17503_8_gram1003_run : box17503_8_gram1002_left.bind (run row17503Orientation.signs 36 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a184a174a154a1a381a081a251a94121a0) = box17503_8_gram1003_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a184a174a154a1a381a081a251a94121a0 box17503_8_gram1003_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a1 box17503_8_gram1003_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a25172514251 box17503_8_gram1003_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x829482548493429382434392934292a142a1a25121a03210 box17503_8_gram1003_run24_eq (box17503_8_gram1003_run32_eq))))

def box17503_8_gram1003 : Tree 11 := .close 36 0x829482548493429382434392934292a142a1a25121a0321021a94296927692a14381a2517251425121a093a851a864a782a571a497a175a184a174a154a1a381a081a251a94121a0
private theorem box17503_8_gram1003_checked : box17503_8_gram1003.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1002_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1003_run (by decide +kernel)

private def box17503_8_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1002_right.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a091a851a891a471a484a174a1a381a081))).map Grid.toRows)
private def box17503_8_gram1004_run0 : Option (Grid 11) := box17503_8_gram1004_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run0_eq : (box17503_8_gram1002_right.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a091a851a891a471a484a174a1a381a081)) = box17503_8_gram1004_run0 := by decide +kernel

private def box17503_8_gram1004_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run0.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a0))).map Grid.toRows)
private def box17503_8_gram1004_run8 : Option (Grid 11) := box17503_8_gram1004_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run8_eq : (box17503_8_gram1004_run0.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a0)) = box17503_8_gram1004_run8 := by decide +kernel

private def box17503_8_gram1004_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run8.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a0))).map Grid.toRows)
private def box17503_8_gram1004_run16 : Option (Grid 11) := box17503_8_gram1004_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run16_eq : (box17503_8_gram1004_run8.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a0)) = box17503_8_gram1004_run16 := by decide +kernel

private def box17503_8_gram1004_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run16.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251))).map Grid.toRows)
private def box17503_8_gram1004_run24 : Option (Grid 11) := box17503_8_gram1004_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run24_eq : (box17503_8_gram1004_run16.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251)) = box17503_8_gram1004_run24 := by decide +kernel

private def box17503_8_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run24.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285))).map Grid.toRows)
private def box17503_8_gram1004_run32 : Option (Grid 11) := box17503_8_gram1004_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run32_eq : (box17503_8_gram1004_run24.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285)) = box17503_8_gram1004_run32 := by decide +kernel

private def box17503_8_gram1004_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run32.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276))).map Grid.toRows)
private def box17503_8_gram1004_run40 : Option (Grid 11) := box17503_8_gram1004_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run40_eq : (box17503_8_gram1004_run32.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276)) = box17503_8_gram1004_run40 := by decide +kernel

private def box17503_8_gram1004_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run40.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084))).map Grid.toRows)
private def box17503_8_gram1004_run48 : Option (Grid 11) := box17503_8_gram1004_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run48_eq : (box17503_8_gram1004_run40.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084)) = box17503_8_gram1004_run48 := by decide +kernel

private def box17503_8_gram1004_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run48.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251))).map Grid.toRows)
private def box17503_8_gram1004_run56 : Option (Grid 11) := box17503_8_gram1004_run56Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run56_eq : (box17503_8_gram1004_run48.bind (run row17503Orientation.signs 8 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251)) = box17503_8_gram1004_run56 := by decide +kernel

private def box17503_8_gram1004_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run56.bind (run row17503Orientation.signs 8 0x321032a8a2858294219442939243824343818490428032104298))).map Grid.toRows)
private def box17503_8_gram1004_run64 : Option (Grid 11) := box17503_8_gram1004_run64Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run64_eq : (box17503_8_gram1004_run56.bind (run row17503Orientation.signs 8 0x321032a8a2858294219442939243824343818490428032104298)) = box17503_8_gram1004_run64 := by decide +kernel

private def box17503_8_gram1004_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1004_run64.bind (run row17503Orientation.signs 5 0x321032a8a28582942194))).map Grid.toRows)
private def box17503_8_gram1004_run72 : Option (Grid 11) := box17503_8_gram1004_run72Rows.map Grid.ofRows
private theorem box17503_8_gram1004_run72_eq : (box17503_8_gram1004_run64.bind (run row17503Orientation.signs 5 0x321032a8a28582942194)) = box17503_8_gram1004_run72 := by decide +kernel

private theorem box17503_8_gram1004_run : box17503_8_gram1002_right.bind (run row17503Orientation.signs 77 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a091a851a891a471a484a174a1a381a081) = box17503_8_gram1004_run72 :=
  run_from_eq row17503Orientation.signs 8 69 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a091a851a891a471a484a174a1a381a081 box17503_8_gram1004_run0_eq (run_from_eq row17503Orientation.signs 8 61 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a0 box17503_8_gram1004_run8_eq (run_from_eq row17503Orientation.signs 8 53 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a0 box17503_8_gram1004_run16_eq (run_from_eq row17503Orientation.signs 8 45 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251 box17503_8_gram1004_run24_eq (run_from_eq row17503Orientation.signs 8 37 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285 box17503_8_gram1004_run32_eq (run_from_eq row17503Orientation.signs 8 29 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276 box17503_8_gram1004_run40_eq (run_from_eq row17503Orientation.signs 8 21 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084 box17503_8_gram1004_run48_eq (run_from_eq row17503Orientation.signs 8 13 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251 box17503_8_gram1004_run56_eq (run_from_eq row17503Orientation.signs 8 5 0x321032a8a2858294219442939243824343818490428032104298 box17503_8_gram1004_run64_eq (box17503_8_gram1004_run72_eq)))))))))

def box17503_8_gram1004 : Tree 11 := .close 77 0x321032a8a28582942194429392438243438184904280321042984098927682a58295905292a142a1a251725121a084909052a041409892769084905292a1a251725121a0509840989276a285905292a1a251725121a08295a285a25121a0509892768295905292a1a251725121a09276a25172514251403121a095a893a897a175a14381a251a94121a091a851a891a471a484a174a1a381a081
private theorem box17503_8_gram1004_checked : box17503_8_gram1004.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1002_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1004_run (by decide +kernel)

def box17503_8_gram1002 : Tree 11 := .split 24 0xa251215051a850a85198a041403195a8954354a193814381a941904153a891a851a8504384a140a1a3814381a0818031 1 10 (103415157306745) box17503_8_gram1003 box17503_8_gram1004
private theorem box17503_8_gram1002_checked : box17503_8_gram1002.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram998_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1002_run box17503_8_gram1002_left_eq box17503_8_gram1002_right_eq box17503_8_gram1003_checked box17503_8_gram1004_checked

def box17503_8_gram998 : Tree 11 := .split 7 0x745175a154a175a853a851a884a1 1 8 (185849149819938) box17503_8_gram999 box17503_8_gram1002
private theorem box17503_8_gram998_checked : box17503_8_gram998.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram997_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram998_run box17503_8_gram998_left_eq box17503_8_gram998_right_eq box17503_8_gram999_checked box17503_8_gram1002_checked

private def box17503_8_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram997_right.bind (run row17503Orientation.signs 5 0xa25191a851a8a083a381))).map Grid.toRows)
private def box17503_8_gram1005_run0 : Option (Grid 11) := box17503_8_gram1005_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1005_run0_eq : (box17503_8_gram997_right.bind (run row17503Orientation.signs 5 0xa25191a851a8a083a381)) = box17503_8_gram1005_run0 := by decide +kernel

private theorem box17503_8_gram1005_run : box17503_8_gram997_right.bind (run row17503Orientation.signs 5 0xa25191a851a8a083a381) = box17503_8_gram1005_run0 :=
  box17503_8_gram1005_run0_eq

private def box17503_8_gram1005_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1005_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1005_left : Option (Grid 11) := box17503_8_gram1005_leftRows.map Grid.ofRows
private theorem box17503_8_gram1005_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1005_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1005_left := by decide +kernel

private def box17503_8_gram1005_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1005_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1005_right : Option (Grid 11) := box17503_8_gram1005_rightRows.map Grid.ofRows
private theorem box17503_8_gram1005_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1005_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1005_right := by decide +kernel

private def box17503_8_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1005_left.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a851a850a8918484a1a3819381a0818031))).map Grid.toRows)
private def box17503_8_gram1006_run0 : Option (Grid 11) := box17503_8_gram1006_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1006_run0_eq : (box17503_8_gram1005_left.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a851a850a8918484a1a3819381a0818031)) = box17503_8_gram1006_run0 := by decide +kernel

private def box17503_8_gram1006_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1006_run0.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a8))).map Grid.toRows)
private def box17503_8_gram1006_run8 : Option (Grid 11) := box17503_8_gram1006_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1006_run8_eq : (box17503_8_gram1006_run0.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a8)) = box17503_8_gram1006_run8 := by decide +kernel

private def box17503_8_gram1006_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1006_run8.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a2859543))).map Grid.toRows)
private def box17503_8_gram1006_run16 : Option (Grid 11) := box17503_8_gram1006_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1006_run16_eq : (box17503_8_gram1006_run8.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a2859543)) = box17503_8_gram1006_run16 := by decide +kernel

private def box17503_8_gram1006_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1006_run16.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a285))).map Grid.toRows)
private def box17503_8_gram1006_run24 : Option (Grid 11) := box17503_8_gram1006_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1006_run24_eq : (box17503_8_gram1006_run16.bind (run row17503Orientation.signs 8 0x30414398409893a7976290527251502121a072969276a285)) = box17503_8_gram1006_run24 := by decide +kernel

private def box17503_8_gram1006_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1006_run24.bind (run row17503Orientation.signs 4 0x30414398409893a7))).map Grid.toRows)
private def box17503_8_gram1006_run32 : Option (Grid 11) := box17503_8_gram1006_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1006_run32_eq : (box17503_8_gram1006_run24.bind (run row17503Orientation.signs 4 0x30414398409893a7)) = box17503_8_gram1006_run32 := by decide +kernel

private theorem box17503_8_gram1006_run : box17503_8_gram1005_left.bind (run row17503Orientation.signs 36 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a851a850a8918484a1a3819381a0818031) = box17503_8_gram1006_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a851a850a8918484a1a3819381a0818031 box17503_8_gram1006_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a8 box17503_8_gram1006_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a2859543 box17503_8_gram1006_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x30414398409893a7976290527251502121a072969276a285 box17503_8_gram1006_run24_eq (box17503_8_gram1006_run32_eq))))

def box17503_8_gram1006 : Tree 11 := .close 36 0x30414398409893a7976290527251502121a072969276a2859285725182a021a0a28582a0a285954375a154a193814381a941903182a053a851a850a8918484a1a3819381a0818031
private theorem box17503_8_gram1006_checked : box17503_8_gram1006.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1005_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1006_run (by decide +kernel)

private def box17503_8_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1005_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a887a575a193814381a251a94121a091a851a884a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1007_run0 : Option (Grid 11) := box17503_8_gram1007_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1007_run0_eq : (box17503_8_gram1005_right.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a887a575a193814381a251a94121a091a851a884a1a381a0818031)) = box17503_8_gram1007_run0 := by decide +kernel

private def box17503_8_gram1007_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1007_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a887a575a193814381a251))).map Grid.toRows)
private def box17503_8_gram1007_run8 : Option (Grid 11) := box17503_8_gram1007_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1007_run8_eq : (box17503_8_gram1007_run0.bind (run row17503Orientation.signs 8 0xa25121a0a25121a0a25121a093a887a575a193814381a251)) = box17503_8_gram1007_run8 := by decide +kernel

private def box17503_8_gram1007_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1007_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0))).map Grid.toRows)
private def box17503_8_gram1007_run16 : Option (Grid 11) := box17503_8_gram1007_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1007_run16_eq : (box17503_8_gram1007_run8.bind (run row17503Orientation.signs 4 0xa25121a0a25121a0)) = box17503_8_gram1007_run16 := by decide +kernel

private theorem box17503_8_gram1007_run : box17503_8_gram1005_right.bind (run row17503Orientation.signs 20 0xa25121a0a25121a0a25121a093a887a575a193814381a251a94121a091a851a884a1a381a0818031) = box17503_8_gram1007_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa25121a0a25121a0a25121a093a887a575a193814381a251a94121a091a851a884a1a381a0818031 box17503_8_gram1007_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa25121a0a25121a0a25121a093a887a575a193814381a251 box17503_8_gram1007_run8_eq (box17503_8_gram1007_run16_eq))

private def box17503_8_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1007_run16 0 0 1 10 (103415157306745) false).map Grid.toRows)
private def box17503_8_gram1007_left : Option (Grid 11) := box17503_8_gram1007_leftRows.map Grid.ofRows
private theorem box17503_8_gram1007_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1007_run16 0 0 1 10 (103415157306745) false = box17503_8_gram1007_left := by decide +kernel

private def box17503_8_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1007_run16 0 0 1 10 (103415157306745) true).map Grid.toRows)
private def box17503_8_gram1007_right : Option (Grid 11) := box17503_8_gram1007_rightRows.map Grid.ofRows
private theorem box17503_8_gram1007_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1007_run16 0 0 1 10 (103415157306745) true = box17503_8_gram1007_right := by decide +kernel

private def box17503_8_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1007_left.bind (run row17503Orientation.signs 8 0x439292a142a1a2514251a94121a0321021a993a89276918497a184a154a1a381a081a2517251a94121a0))).map Grid.toRows)
private def box17503_8_gram1008_run0 : Option (Grid 11) := box17503_8_gram1008_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1008_run0_eq : (box17503_8_gram1007_left.bind (run row17503Orientation.signs 8 0x439292a142a1a2514251a94121a0321021a993a89276918497a184a154a1a381a081a2517251a94121a0)) = box17503_8_gram1008_run0 := by decide +kernel

private def box17503_8_gram1008_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1008_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a2514251a94121a0321021a993a89276918497a1))).map Grid.toRows)
private def box17503_8_gram1008_run8 : Option (Grid 11) := box17503_8_gram1008_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1008_run8_eq : (box17503_8_gram1008_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a2514251a94121a0321021a993a89276918497a1)) = box17503_8_gram1008_run8 := by decide +kernel

private def box17503_8_gram1008_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1008_run8.bind (run row17503Orientation.signs 5 0x439292a142a1a2514251))).map Grid.toRows)
private def box17503_8_gram1008_run16 : Option (Grid 11) := box17503_8_gram1008_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1008_run16_eq : (box17503_8_gram1008_run8.bind (run row17503Orientation.signs 5 0x439292a142a1a2514251)) = box17503_8_gram1008_run16 := by decide +kernel

private theorem box17503_8_gram1008_run : box17503_8_gram1007_left.bind (run row17503Orientation.signs 21 0x439292a142a1a2514251a94121a0321021a993a89276918497a184a154a1a381a081a2517251a94121a0) = box17503_8_gram1008_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x439292a142a1a2514251a94121a0321021a993a89276918497a184a154a1a381a081a2517251a94121a0 box17503_8_gram1008_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x439292a142a1a2514251a94121a0321021a993a89276918497a1 box17503_8_gram1008_run8_eq (box17503_8_gram1008_run16_eq))

def box17503_8_gram1008 : Tree 11 := .close 21 0x439292a142a1a2514251a94121a0321021a993a89276918497a184a154a1a381a081a2517251a94121a0
private theorem box17503_8_gram1008_checked : box17503_8_gram1008.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1007_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1008_run (by decide +kernel)

private def box17503_8_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1007_right.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a94397a184a1a381a081a2517251a94121a0))).map Grid.toRows)
private def box17503_8_gram1009_run0 : Option (Grid 11) := box17503_8_gram1009_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1009_run0_eq : (box17503_8_gram1007_right.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a94397a184a1a381a081a2517251a94121a0)) = box17503_8_gram1009_run0 := by decide +kernel

private def box17503_8_gram1009_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1009_run0.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a943))).map Grid.toRows)
private def box17503_8_gram1009_run8 : Option (Grid 11) := box17503_8_gram1009_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1009_run8_eq : (box17503_8_gram1009_run0.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a943)) = box17503_8_gram1009_run8 := by decide +kernel

private def box17503_8_gram1009_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1009_run8.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a941))).map Grid.toRows)
private def box17503_8_gram1009_run16 : Option (Grid 11) := box17503_8_gram1009_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1009_run16_eq : (box17503_8_gram1009_run8.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a941)) = box17503_8_gram1009_run16 := by decide +kernel

private def box17503_8_gram1009_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1009_run16.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a9439543))).map Grid.toRows)
private def box17503_8_gram1009_run24 : Option (Grid 11) := box17503_8_gram1009_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1009_run24_eq : (box17503_8_gram1009_run16.bind (run row17503Orientation.signs 8 0xa21021a9a29882a7729692768295a9439543)) = box17503_8_gram1009_run24 := by decide +kernel

private def box17503_8_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1009_run24.bind (run row17503Orientation.signs 1 0xa210))).map Grid.toRows)
private def box17503_8_gram1009_run32 : Option (Grid 11) := box17503_8_gram1009_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1009_run32_eq : (box17503_8_gram1009_run24.bind (run row17503Orientation.signs 1 0xa210)) = box17503_8_gram1009_run32 := by decide +kernel

private theorem box17503_8_gram1009_run : box17503_8_gram1007_right.bind (run row17503Orientation.signs 33 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a94397a184a1a381a081a2517251a94121a0) = box17503_8_gram1009_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a94397a184a1a381a081a2517251a94121a0 box17503_8_gram1009_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a943 box17503_8_gram1009_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a941 box17503_8_gram1009_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa21021a9a29882a7729692768295a9439543 box17503_8_gram1009_run24_eq (box17503_8_gram1009_run32_eq))))

def box17503_8_gram1009 : Tree 11 := .close 33 0xa21021a9a29882a7729692768295a943954397a187a154a192a14381a2517251a94121a093a853a891a851a892769184a94397a184a1a381a081a2517251a94121a0
private theorem box17503_8_gram1009_checked : box17503_8_gram1009.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1007_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1009_run (by decide +kernel)

def box17503_8_gram1007 : Tree 11 := .split 20 0xa25121a0a25121a0a25121a093a887a575a193814381a251a94121a091a851a884a1a381a0818031 1 10 (103415157306745) box17503_8_gram1008 box17503_8_gram1009
private theorem box17503_8_gram1007_checked : box17503_8_gram1007.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1005_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1007_run box17503_8_gram1007_left_eq box17503_8_gram1007_right_eq box17503_8_gram1008_checked box17503_8_gram1009_checked

def box17503_8_gram1005 : Tree 11 := .split 5 0xa25191a851a8a083a381 1 8 (185849149819938) box17503_8_gram1006 box17503_8_gram1007
private theorem box17503_8_gram1005_checked : box17503_8_gram1005.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram997_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1005_run box17503_8_gram1005_left_eq box17503_8_gram1005_right_eq box17503_8_gram1006_checked box17503_8_gram1007_checked

def box17503_8_gram997 : Tree 11 := .split 0 0x0 8 10 (-84480884863233) box17503_8_gram998 box17503_8_gram1005
theorem box17503_8_gram997_checked : box17503_8_gram997.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram996_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram997_run box17503_8_gram997_left_eq box17503_8_gram997_right_eq box17503_8_gram998_checked box17503_8_gram1005_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
