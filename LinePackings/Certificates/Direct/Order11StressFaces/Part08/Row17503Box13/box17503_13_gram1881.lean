module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box13.Bounds

/-! # Gram checks for row 17503 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_13_gram1881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1880_left.bind (run row17503Orientation.signs 4 0x9041918340a18031))).map Grid.toRows)
private def box17503_13_gram1881_run0 : Option (Grid 11) := box17503_13_gram1881_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1881_run0_eq : (box17503_13_gram1880_left.bind (run row17503Orientation.signs 4 0x9041918340a18031)) = box17503_13_gram1881_run0 := by decide +kernel

private theorem box17503_13_gram1881_run : box17503_13_gram1880_left.bind (run row17503Orientation.signs 4 0x9041918340a18031) = box17503_13_gram1881_run0 :=
  box17503_13_gram1881_run0_eq

private def box17503_13_gram1881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1881_run0 0 0 8 10 (-14568752610478) false).map Grid.toRows)
private def box17503_13_gram1881_left : Option (Grid 11) := box17503_13_gram1881_leftRows.map Grid.ofRows
private theorem box17503_13_gram1881_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1881_run0 0 0 8 10 (-14568752610478) false = box17503_13_gram1881_left := by decide +kernel

private def box17503_13_gram1881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1881_run0 0 0 8 10 (-14568752610478) true).map Grid.toRows)
private def box17503_13_gram1881_right : Option (Grid 11) := box17503_13_gram1881_rightRows.map Grid.ofRows
private theorem box17503_13_gram1881_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1881_run0 0 0 8 10 (-14568752610478) true = box17503_13_gram1881_right := by decide +kernel

private def box17503_13_gram1882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1881_left.bind (run row17503Orientation.signs 3 0xa28587a3a381))).map Grid.toRows)
private def box17503_13_gram1882_run0 : Option (Grid 11) := box17503_13_gram1882_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1882_run0_eq : (box17503_13_gram1881_left.bind (run row17503Orientation.signs 3 0xa28587a3a381)) = box17503_13_gram1882_run0 := by decide +kernel

private theorem box17503_13_gram1882_run : box17503_13_gram1881_left.bind (run row17503Orientation.signs 3 0xa28587a3a381) = box17503_13_gram1882_run0 :=
  box17503_13_gram1882_run0_eq

private def box17503_13_gram1882_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1882_run0 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1882_left : Option (Grid 11) := box17503_13_gram1882_leftRows.map Grid.ofRows
private theorem box17503_13_gram1882_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1882_run0 0 0 1 10 (113591201807175) false = box17503_13_gram1882_left := by decide +kernel

private def box17503_13_gram1882_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1882_run0 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1882_right : Option (Grid 11) := box17503_13_gram1882_rightRows.map Grid.ofRows
private theorem box17503_13_gram1882_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1882_run0 0 0 1 10 (113591201807175) true = box17503_13_gram1882_right := by decide +kernel

private def box17503_13_gram1883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1882_left.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a371703175a871a8a0879184708387a184a1a081))).map Grid.toRows)
private def box17503_13_gram1883_run0 : Option (Grid 11) := box17503_13_gram1883_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1883_run0_eq : (box17503_13_gram1882_left.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a371703175a871a8a0879184708387a184a1a081)) = box17503_13_gram1883_run0 := by decide +kernel

private def box17503_13_gram1883_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1883_run0.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a3717031))).map Grid.toRows)
private def box17503_13_gram1883_run8 : Option (Grid 11) := box17503_13_gram1883_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1883_run8_eq : (box17503_13_gram1883_run0.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a3717031)) = box17503_13_gram1883_run8 := by decide +kernel

private def box17503_13_gram1883_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1883_run8.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a8a0877285a974))).map Grid.toRows)
private def box17503_13_gram1883_run16 : Option (Grid 11) := box17503_13_gram1883_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1883_run16_eq : (box17503_13_gram1883_run8.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781923184a03270723093a8a0877285a974)) = box17503_13_gram1883_run16 := by decide +kernel

private def box17503_13_gram1883_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1883_run16.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781))).map Grid.toRows)
private def box17503_13_gram1883_run24 : Option (Grid 11) := box17503_13_gram1883_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1883_run24_eq : (box17503_13_gram1883_run16.bind (run row17503Orientation.signs 8 0x92312130321021977296927691849781)) = box17503_13_gram1883_run24 := by decide +kernel

private theorem box17503_13_gram1883_run : box17503_13_gram1882_left.bind (run row17503Orientation.signs 32 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a371703175a871a8a0879184708387a184a1a081) = box17503_13_gram1883_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a371703175a871a8a0879184708387a184a1a081 box17503_13_gram1883_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a3717031 box17503_13_gram1883_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x92312130321021977296927691849781923184a03270723093a8a0877285a974 box17503_13_gram1883_run16_eq (box17503_13_gram1883_run24_eq)))

def box17503_13_gram1883 : Tree 11 := .close 32 0x92312130321021977296927691849781923184a03270723093a8a0877285a974918374a140a1978174819381a371703175a871a8a0879184708387a184a1a081
private theorem box17503_13_gram1883_checked : box17503_13_gram1883.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1882_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1883_run (by decide +kernel)

private def box17503_13_gram1884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1882_right.bind (run row17503Orientation.signs 8 0x87a1745187a575a154a151a851a4918484a1))).map Grid.toRows)
private def box17503_13_gram1884_run0 : Option (Grid 11) := box17503_13_gram1884_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1884_run0_eq : (box17503_13_gram1882_right.bind (run row17503Orientation.signs 8 0x87a1745187a575a154a151a851a4918484a1)) = box17503_13_gram1884_run0 := by decide +kernel

private def box17503_13_gram1884_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1884_run0.bind (run row17503Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box17503_13_gram1884_run8 : Option (Grid 11) := box17503_13_gram1884_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1884_run8_eq : (box17503_13_gram1884_run0.bind (run row17503Orientation.signs 1 0x87a1)) = box17503_13_gram1884_run8 := by decide +kernel

private theorem box17503_13_gram1884_run : box17503_13_gram1882_right.bind (run row17503Orientation.signs 9 0x87a1745187a575a154a151a851a4918484a1) = box17503_13_gram1884_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a1745187a575a154a151a851a4918484a1 box17503_13_gram1884_run0_eq (box17503_13_gram1884_run8_eq)

private def box17503_13_gram1884_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1884_run8 0 0 1 8 (164169362333132) false).map Grid.toRows)
private def box17503_13_gram1884_left : Option (Grid 11) := box17503_13_gram1884_leftRows.map Grid.ofRows
private theorem box17503_13_gram1884_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1884_run8 0 0 1 8 (164169362333132) false = box17503_13_gram1884_left := by decide +kernel

private def box17503_13_gram1884_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1884_run8 0 0 1 8 (164169362333132) true).map Grid.toRows)
private def box17503_13_gram1884_right : Option (Grid 11) := box17503_13_gram1884_rightRows.map Grid.ofRows
private theorem box17503_13_gram1884_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1884_run8 0 0 1 8 (164169362333132) true = box17503_13_gram1884_right := by decide +kernel

private def box17503_13_gram1885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1884_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819381923121a03270723071a870a8a087918487a184a19381a0818031))).map Grid.toRows)
private def box17503_13_gram1885_run0 : Option (Grid 11) := box17503_13_gram1885_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1885_run0_eq : (box17503_13_gram1884_left.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819381923121a03270723071a870a8a087918487a184a19381a0818031)) = box17503_13_gram1885_run0 := by decide +kernel

private def box17503_13_gram1885_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1885_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819381923121a03270723071a8))).map Grid.toRows)
private def box17503_13_gram1885_run8 : Option (Grid 11) := box17503_13_gram1885_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1885_run8_eq : (box17503_13_gram1885_run0.bind (run row17503Orientation.signs 8 0x93212130321021977296927697819381923121a03270723071a8)) = box17503_13_gram1885_run8 := by decide +kernel

private def box17503_13_gram1885_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1885_run8.bind (run row17503Orientation.signs 5 0x93212130321021977296))).map Grid.toRows)
private def box17503_13_gram1885_run16 : Option (Grid 11) := box17503_13_gram1885_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1885_run16_eq : (box17503_13_gram1885_run8.bind (run row17503Orientation.signs 5 0x93212130321021977296)) = box17503_13_gram1885_run16 := by decide +kernel

private theorem box17503_13_gram1885_run : box17503_13_gram1884_left.bind (run row17503Orientation.signs 21 0x93212130321021977296927697819381923121a03270723071a870a8a087918487a184a19381a0818031) = box17503_13_gram1885_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x93212130321021977296927697819381923121a03270723071a870a8a087918487a184a19381a0818031 box17503_13_gram1885_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x93212130321021977296927697819381923121a03270723071a8 box17503_13_gram1885_run8_eq (box17503_13_gram1885_run16_eq))

def box17503_13_gram1885 : Tree 11 := .close 21 0x93212130321021977296927697819381923121a03270723071a870a8a087918487a184a19381a0818031
private theorem box17503_13_gram1885_checked : box17503_13_gram1885.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1884_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1885_run (by decide +kernel)

private def box17503_13_gram1886_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1884_right.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a851a870a8918384a1a3819381a0818031))).map Grid.toRows)
private def box17503_13_gram1886_run0 : Option (Grid 11) := box17503_13_gram1886_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run0_eq : (box17503_13_gram1884_right.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a851a870a8918384a1a3819381a0818031)) = box17503_13_gram1886_run0 := by decide +kernel

private def box17503_13_gram1886_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1886_run0.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a8))).map Grid.toRows)
private def box17503_13_gram1886_run8 : Option (Grid 11) := box17503_13_gram1886_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run8_eq : (box17503_13_gram1886_run0.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a8)) = box17503_13_gram1886_run8 := by decide +kernel

private def box17503_13_gram1886_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1886_run8.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a1))).map Grid.toRows)
private def box17503_13_gram1886_run16 : Option (Grid 11) := box17503_13_gram1886_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run16_eq : (box17503_13_gram1886_run8.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a1)) = box17503_13_gram1886_run16 := by decide +kernel

private def box17503_13_gram1886_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1886_run16.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380))).map Grid.toRows)
private def box17503_13_gram1886_run24 : Option (Grid 11) := box17503_13_gram1886_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run24_eq : (box17503_13_gram1886_run16.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380)) = box17503_13_gram1886_run24 := by decide +kernel

private def box17503_13_gram1886_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1886_run24.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a02130))).map Grid.toRows)
private def box17503_13_gram1886_run32 : Option (Grid 11) := box17503_13_gram1886_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run32_eq : (box17503_13_gram1886_run24.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a02130)) = box17503_13_gram1886_run32 := by decide +kernel

private def box17503_13_gram1886_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1886_run32.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a83285))).map Grid.toRows)
private def box17503_13_gram1886_run40 : Option (Grid 11) := box17503_13_gram1886_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run40_eq : (box17503_13_gram1886_run32.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a83285)) = box17503_13_gram1886_run40 := by decide +kernel

private def box17503_13_gram1886_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1886_run40.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296))).map Grid.toRows)
private def box17503_13_gram1886_run48 : Option (Grid 11) := box17503_13_gram1886_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run48_eq : (box17503_13_gram1886_run40.bind (run row17503Orientation.signs 8 0x84104098907697a46072a9807296907660729781923121307296)) = box17503_13_gram1886_run48 := by decide +kernel

private def box17503_13_gram1886_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1886_run48.bind (run row17503Orientation.signs 5 0x84104098907697a46072))).map Grid.toRows)
private def box17503_13_gram1886_run56 : Option (Grid 11) := box17503_13_gram1886_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1886_run56_eq : (box17503_13_gram1886_run48.bind (run row17503Orientation.signs 5 0x84104098907697a46072)) = box17503_13_gram1886_run56 := by decide +kernel

private theorem box17503_13_gram1886_run : box17503_13_gram1884_right.bind (run row17503Orientation.signs 61 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a851a870a8918384a1a3819381a0818031) = box17503_13_gram1886_run56 :=
  run_from_eq row17503Orientation.signs 8 53 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a851a870a8918384a1a3819381a0818031 box17503_13_gram1886_run0_eq (run_from_eq row17503Orientation.signs 8 45 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a8 box17503_13_gram1886_run8_eq (run_from_eq row17503Orientation.signs 8 37 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a1 box17503_13_gram1886_run16_eq (run_from_eq row17503Orientation.signs 8 29 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380 box17503_13_gram1886_run24_eq (run_from_eq row17503Orientation.signs 8 21 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a02130 box17503_13_gram1886_run32_eq (run_from_eq row17503Orientation.signs 8 13 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a83285 box17503_13_gram1886_run40_eq (run_from_eq row17503Orientation.signs 8 5 0x84104098907697a46072a9807296907660729781923121307296 box17503_13_gram1886_run48_eq (box17503_13_gram1886_run56_eq)))))))

def box17503_13_gram1886 : Tree 11 := .close 61 0x84104098907697a46072a9807296907660729781923121307296328591839781923182a0213093a8328591849183a981a251a94184a082a0213093a83285918340a1a251a94182a0a380213093a8a08791843254918374a154a193814381a2514251a941723053a871a851a870a8918384a1a3819381a0818031
private theorem box17503_13_gram1886_checked : box17503_13_gram1886.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1884_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1886_run (by decide +kernel)

def box17503_13_gram1884 : Tree 11 := .split 9 0x87a1745187a575a154a151a851a4918484a1 1 8 (164169362333132) box17503_13_gram1885 box17503_13_gram1886
private theorem box17503_13_gram1884_checked : box17503_13_gram1884.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1882_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1884_run box17503_13_gram1884_left_eq box17503_13_gram1884_right_eq box17503_13_gram1885_checked box17503_13_gram1886_checked

def box17503_13_gram1882 : Tree 11 := .split 3 0xa28587a3a381 1 10 (113591201807175) box17503_13_gram1883 box17503_13_gram1884
private theorem box17503_13_gram1882_checked : box17503_13_gram1882.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1881_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1882_run box17503_13_gram1882_left_eq box17503_13_gram1882_right_eq box17503_13_gram1883_checked box17503_13_gram1884_checked

private def box17503_13_gram1887_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1881_right.bind (run row17503Orientation.signs 8 0x87a35183438153a851a850a884a1a381a081))).map Grid.toRows)
private def box17503_13_gram1887_run0 : Option (Grid 11) := box17503_13_gram1887_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1887_run0_eq : (box17503_13_gram1881_right.bind (run row17503Orientation.signs 8 0x87a35183438153a851a850a884a1a381a081)) = box17503_13_gram1887_run0 := by decide +kernel

private def box17503_13_gram1887_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1887_run0.bind (run row17503Orientation.signs 1 0x87a3))).map Grid.toRows)
private def box17503_13_gram1887_run8 : Option (Grid 11) := box17503_13_gram1887_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1887_run8_eq : (box17503_13_gram1887_run0.bind (run row17503Orientation.signs 1 0x87a3)) = box17503_13_gram1887_run8 := by decide +kernel

private theorem box17503_13_gram1887_run : box17503_13_gram1881_right.bind (run row17503Orientation.signs 9 0x87a35183438153a851a850a884a1a381a081) = box17503_13_gram1887_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x87a35183438153a851a850a884a1a381a081 box17503_13_gram1887_run0_eq (box17503_13_gram1887_run8_eq)

private def box17503_13_gram1887_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1887_run8 0 0 1 10 (113591201807175) false).map Grid.toRows)
private def box17503_13_gram1887_left : Option (Grid 11) := box17503_13_gram1887_leftRows.map Grid.ofRows
private theorem box17503_13_gram1887_left_eq : splitChild? row17503Orientation.signs box17503_13_gram1887_run8 0 0 1 10 (113591201807175) false = box17503_13_gram1887_left := by decide +kernel

private def box17503_13_gram1887_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_13_gram1887_run8 0 0 1 10 (113591201807175) true).map Grid.toRows)
private def box17503_13_gram1887_right : Option (Grid 11) := box17503_13_gram1887_rightRows.map Grid.ofRows
private theorem box17503_13_gram1887_right_eq : splitChild? row17503Orientation.signs box17503_13_gram1887_run8 0 0 1 10 (113591201807175) true = box17503_13_gram1887_right := by decide +kernel

private def box17503_13_gram1888_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1887_left.bind (run row17503Orientation.signs 8 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a0879184718370838173807387a175a140a1))).map Grid.toRows)
private def box17503_13_gram1888_run0 : Option (Grid 11) := box17503_13_gram1888_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1888_run0_eq : (box17503_13_gram1887_left.bind (run row17503Orientation.signs 8 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a0879184718370838173807387a175a140a1)) = box17503_13_gram1888_run0 := by decide +kernel

private def box17503_13_gram1888_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1888_run0.bind (run row17503Orientation.signs 8 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a087))).map Grid.toRows)
private def box17503_13_gram1888_run8 : Option (Grid 11) := box17503_13_gram1888_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1888_run8_eq : (box17503_13_gram1888_run0.bind (run row17503Orientation.signs 8 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a087)) = box17503_13_gram1888_run8 := by decide +kernel

private def box17503_13_gram1888_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1888_run8.bind (run row17503Orientation.signs 8 0x90769084605484a140a19781a0816571))).map Grid.toRows)
private def box17503_13_gram1888_run16 : Option (Grid 11) := box17503_13_gram1888_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1888_run16_eq : (box17503_13_gram1888_run8.bind (run row17503Orientation.signs 8 0x90769084605484a140a19781a0816571)) = box17503_13_gram1888_run16 := by decide +kernel

private theorem box17503_13_gram1888_run : box17503_13_gram1887_left.bind (run row17503Orientation.signs 24 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a0879184718370838173807387a175a140a1) = box17503_13_gram1888_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a0879184718370838173807387a175a140a1 box17503_13_gram1888_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a087 box17503_13_gram1888_run8_eq (box17503_13_gram1888_run16_eq))

def box17503_13_gram1888 : Tree 11 := .close 24 0x90769084605484a140a19781a0816571803154a075a850a86198a1875187a0879184718370838173807387a175a140a1
private theorem box17503_13_gram1888_checked : box17503_13_gram1888.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1887_left = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1888_run (by decide +kernel)

private def box17503_13_gram1889_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1887_right.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a887a551a46194918475a184a140a1a041))).map Grid.toRows)
private def box17503_13_gram1889_run0 : Option (Grid 11) := box17503_13_gram1889_run0Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run0_eq : (box17503_13_gram1887_right.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a887a551a46194918475a184a140a1a041)) = box17503_13_gram1889_run0 := by decide +kernel

private def box17503_13_gram1889_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1889_run0.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a8))).map Grid.toRows)
private def box17503_13_gram1889_run8 : Option (Grid 11) := box17503_13_gram1889_run8Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run8_eq : (box17503_13_gram1889_run0.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a8)) = box17503_13_gram1889_run8 := by decide +kernel

private def box17503_13_gram1889_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1889_run8.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a087))).map Grid.toRows)
private def box17503_13_gram1889_run16 : Option (Grid 11) := box17503_13_gram1889_run16Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run16_eq : (box17503_13_gram1889_run8.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a087)) = box17503_13_gram1889_run16 := by decide +kernel

private def box17503_13_gram1889_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1889_run16.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371))).map Grid.toRows)
private def box17503_13_gram1889_run24 : Option (Grid 11) := box17503_13_gram1889_run24Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run24_eq : (box17503_13_gram1889_run16.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371)) = box17503_13_gram1889_run24 := by decide +kernel

private def box17503_13_gram1889_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1889_run24.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230))).map Grid.toRows)
private def box17503_13_gram1889_run32 : Option (Grid 11) := box17503_13_gram1889_run32Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run32_eq : (box17503_13_gram1889_run24.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230)) = box17503_13_gram1889_run32 := by decide +kernel

private def box17503_13_gram1889_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1889_run32.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183))).map Grid.toRows)
private def box17503_13_gram1889_run40 : Option (Grid 11) := box17503_13_gram1889_run40Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run40_eq : (box17503_13_gram1889_run32.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183)) = box17503_13_gram1889_run40 := by decide +kernel

private def box17503_13_gram1889_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1889_run40.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a941))).map Grid.toRows)
private def box17503_13_gram1889_run48 : Option (Grid 11) := box17503_13_gram1889_run48Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run48_eq : (box17503_13_gram1889_run40.bind (run row17503Orientation.signs 8 0x809490629231324093a860a84296927686944251a941)) = box17503_13_gram1889_run48 := by decide +kernel

private def box17503_13_gram1889_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_13_gram1889_run48.bind (run row17503Orientation.signs 3 0x809490629231))).map Grid.toRows)
private def box17503_13_gram1889_run56 : Option (Grid 11) := box17503_13_gram1889_run56Rows.map Grid.ofRows
private theorem box17503_13_gram1889_run56_eq : (box17503_13_gram1889_run48.bind (run row17503Orientation.signs 3 0x809490629231)) = box17503_13_gram1889_run56 := by decide +kernel

private theorem box17503_13_gram1889_run : box17503_13_gram1887_right.bind (run row17503Orientation.signs 59 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a887a551a46194918475a184a140a1a041) = box17503_13_gram1889_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a887a551a46194918475a184a140a1a041 box17503_13_gram1889_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a8 box17503_13_gram1889_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a087 box17503_13_gram1889_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371 box17503_13_gram1889_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230 box17503_13_gram1889_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183 box17503_13_gram1889_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x809490629231324093a860a84296927686944251a941 box17503_13_gram1889_run48_eq (box17503_13_gram1889_run56_eq)))))))

def box17503_13_gram1889 : Tree 11 := .close 59 0x809490629231324093a860a84296927686944251a9419231972164502130927632a591849183978193816571a251725184a054a07230213053a8a08732a56194918440a1a371703184a0645075a853a871a8a387a0879183708387a19381657175a854a851a887a551a46194918475a184a140a1a041
private theorem box17503_13_gram1889_checked : box17503_13_gram1889.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1887_right = true :=
  Tree.checkToFrom_close_eq box17503_13_gram1889_run (by decide +kernel)

def box17503_13_gram1887 : Tree 11 := .split 9 0x87a35183438153a851a850a884a1a381a081 1 10 (113591201807175) box17503_13_gram1888 box17503_13_gram1889
private theorem box17503_13_gram1887_checked : box17503_13_gram1887.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1881_right = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1887_run box17503_13_gram1887_left_eq box17503_13_gram1887_right_eq box17503_13_gram1888_checked box17503_13_gram1889_checked

def box17503_13_gram1881 : Tree 11 := .split 4 0x9041918340a18031 8 10 (-14568752610478) box17503_13_gram1882 box17503_13_gram1887
theorem box17503_13_gram1881_checked : box17503_13_gram1881.checkToFrom row17503Orientation.signs (fun _ => false) box17503_13_gram1880_left = true :=
  Tree.checkToFrom_split_eq box17503_13_gram1881_run box17503_13_gram1881_left_eq box17503_13_gram1881_right_eq box17503_13_gram1882_checked box17503_13_gram1887_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
