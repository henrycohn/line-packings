module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21995Box10.Bounds

/-! # Gram checks for row 21995 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21995_10_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram110_right.bind (run row21995Orientation.signs 2 0x73855310))).map Grid.toRows)
private def box21995_10_gram118_run0 : Option (Grid 12) := box21995_10_gram118_run0Rows.map Grid.ofRows
private theorem box21995_10_gram118_run0_eq : (box21995_10_gram110_right.bind (run row21995Orientation.signs 2 0x73855310)) = box21995_10_gram118_run0 := by decide +kernel

private theorem box21995_10_gram118_run : box21995_10_gram110_right.bind (run row21995Orientation.signs 2 0x73855310) = box21995_10_gram118_run0 :=
  box21995_10_gram118_run0_eq

private def box21995_10_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram118_run0 0 0 1 11 (109305216437151) false).map Grid.toRows)
private def box21995_10_gram118_left : Option (Grid 12) := box21995_10_gram118_leftRows.map Grid.ofRows
private theorem box21995_10_gram118_left_eq : splitChild? row21995Orientation.signs box21995_10_gram118_run0 0 0 1 11 (109305216437151) false = box21995_10_gram118_left := by decide +kernel

private def box21995_10_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram118_run0 0 0 1 11 (109305216437151) true).map Grid.toRows)
private def box21995_10_gram118_right : Option (Grid 12) := box21995_10_gram118_rightRows.map Grid.ofRows
private theorem box21995_10_gram118_right_eq : splitChild? row21995Orientation.signs box21995_10_gram118_run0 0 0 1 11 (109305216437151) true = box21995_10_gram118_right := by decide +kernel

private def box21995_10_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram118_left.bind (run row21995Orientation.signs 1 0x85b1))).map Grid.toRows)
private def box21995_10_gram119_run0 : Option (Grid 12) := box21995_10_gram119_run0Rows.map Grid.ofRows
private theorem box21995_10_gram119_run0_eq : (box21995_10_gram118_left.bind (run row21995Orientation.signs 1 0x85b1)) = box21995_10_gram119_run0 := by decide +kernel

private theorem box21995_10_gram119_run : box21995_10_gram118_left.bind (run row21995Orientation.signs 1 0x85b1) = box21995_10_gram119_run0 :=
  box21995_10_gram119_run0_eq

private def box21995_10_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram119_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram119_left : Option (Grid 12) := box21995_10_gram119_leftRows.map Grid.ofRows
private theorem box21995_10_gram119_left_eq : splitChild? row21995Orientation.signs box21995_10_gram119_run0 0 0 0 5 (180992528717309) false = box21995_10_gram119_left := by decide +kernel

private def box21995_10_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram119_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram119_right : Option (Grid 12) := box21995_10_gram119_rightRows.map Grid.ofRows
private theorem box21995_10_gram119_right_eq : splitChild? row21995Orientation.signs box21995_10_gram119_run0 0 0 0 5 (180992528717309) true = box21995_10_gram119_right := by decide +kernel

private def box21995_10_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram119_left.bind (run row21995Orientation.signs 32 0x7385753285b173858153753285b173858153753285b173858153753285b1b4607385815360b2753285b1b781b6907385815360b270527532713285b1b6907385815360b2753285b1b6907385815360b2753285b1b6907385815360b2753285b1b690b7207120321081537053b251b05121505310))).map Grid.toRows)
private def box21995_10_gram120_run0 : Option (Grid 12) := box21995_10_gram120_run0Rows.map Grid.ofRows
private theorem box21995_10_gram120_run0_eq : (box21995_10_gram119_left.bind (run row21995Orientation.signs 32 0x7385753285b173858153753285b173858153753285b173858153753285b1b4607385815360b2753285b1b781b6907385815360b270527532713285b1b6907385815360b2753285b1b6907385815360b2753285b1b6907385815360b2753285b1b690b7207120321081537053b251b05121505310)) = box21995_10_gram120_run0 := by decide +kernel

private def box21995_10_gram120_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram120_run0.bind (run row21995Orientation.signs 26 0x7385753285b173858153753285b173858153753285b173858153753285b1b4607385815360b2753285b1b781b6907385815360b2))).map Grid.toRows)
private def box21995_10_gram120_run32 : Option (Grid 12) := box21995_10_gram120_run32Rows.map Grid.ofRows
private theorem box21995_10_gram120_run32_eq : (box21995_10_gram120_run0.bind (run row21995Orientation.signs 26 0x7385753285b173858153753285b173858153753285b173858153753285b1b4607385815360b2753285b1b781b6907385815360b2)) = box21995_10_gram120_run32 := by decide +kernel

private theorem box21995_10_gram120_run : box21995_10_gram119_left.bind (run row21995Orientation.signs 58 0x7385753285b173858153753285b173858153753285b173858153753285b1b4607385815360b2753285b1b781b6907385815360b270527532713285b1b6907385815360b2753285b1b6907385815360b2753285b1b6907385815360b2753285b1b690b7207120321081537053b251b05121505310) = box21995_10_gram120_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x7385753285b173858153753285b173858153753285b173858153753285b1b4607385815360b2753285b1b781b6907385815360b270527532713285b1b6907385815360b2753285b1b6907385815360b2753285b1b6907385815360b2753285b1b690b7207120321081537053b251b05121505310 box21995_10_gram120_run0_eq (box21995_10_gram120_run32_eq)

private def box21995_10_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram120_run32 0 0 1 11 (106475233184721) false).map Grid.toRows)
private def box21995_10_gram120_left : Option (Grid 12) := box21995_10_gram120_leftRows.map Grid.ofRows
private theorem box21995_10_gram120_left_eq : splitChild? row21995Orientation.signs box21995_10_gram120_run32 0 0 1 11 (106475233184721) false = box21995_10_gram120_left := by decide +kernel

private def box21995_10_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram120_run32 0 0 1 11 (106475233184721) true).map Grid.toRows)
private def box21995_10_gram120_right : Option (Grid 12) := box21995_10_gram120_rightRows.map Grid.ofRows
private theorem box21995_10_gram120_right_eq : splitChild? row21995Orientation.signs box21995_10_gram120_run32 0 0 1 11 (106475233184721) true = box21995_10_gram120_right := by decide +kernel

private def box21995_10_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram120_left.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b69074ba71baa1b461749083607276527642b732753274b142b1b781b471b45174517051b46074ba71ba7385a16498b365b261b260b2b732753285b154b15471a6b0b690b4608130b31074baa087738580b3a8b2a0b260b2b732753285b154b182b1b781b351b251b051))).map Grid.toRows)
private def box21995_10_gram121_run0 : Option (Grid 12) := box21995_10_gram121_run0Rows.map Grid.ofRows
private theorem box21995_10_gram121_run0_eq : (box21995_10_gram120_left.bind (run row21995Orientation.signs 32 0x746276b142b1b781b471b69074ba71baa1b461749083607276527642b732753274b142b1b781b471b45174517051b46074ba71ba7385a16498b365b261b260b2b732753285b154b15471a6b0b690b4608130b31074baa087738580b3a8b2a0b260b2b732753285b154b182b1b781b351b251b051)) = box21995_10_gram121_run0 := by decide +kernel

private def box21995_10_gram121_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram121_run0.bind (run row21995Orientation.signs 26 0x746276b142b1b781b471b69074ba71baa1b461749083607276527642b732753274b142b1b781b471b45174517051b46074ba71ba))).map Grid.toRows)
private def box21995_10_gram121_run32 : Option (Grid 12) := box21995_10_gram121_run32Rows.map Grid.ofRows
private theorem box21995_10_gram121_run32_eq : (box21995_10_gram121_run0.bind (run row21995Orientation.signs 26 0x746276b142b1b781b471b69074ba71baa1b461749083607276527642b732753274b142b1b781b471b45174517051b46074ba71ba)) = box21995_10_gram121_run32 := by decide +kernel

private theorem box21995_10_gram121_run : box21995_10_gram120_left.bind (run row21995Orientation.signs 58 0x746276b142b1b781b471b69074ba71baa1b461749083607276527642b732753274b142b1b781b471b45174517051b46074ba71ba7385a16498b365b261b260b2b732753285b154b15471a6b0b690b4608130b31074baa087738580b3a8b2a0b260b2b732753285b154b182b1b781b351b251b051) = box21995_10_gram121_run32 :=
  run_from_eq row21995Orientation.signs 32 26 0x746276b142b1b781b471b69074ba71baa1b461749083607276527642b732753274b142b1b781b471b45174517051b46074ba71ba7385a16498b365b261b260b2b732753285b154b15471a6b0b690b4608130b31074baa087738580b3a8b2a0b260b2b732753285b154b182b1b781b351b251b051 box21995_10_gram121_run0_eq (box21995_10_gram121_run32_eq)

def box21995_10_gram121 : Tree 12 := .close 58 0x746276b142b1b781b471b69074ba71baa1b461749083607276527642b732753274b142b1b781b471b45174517051b46074ba71ba7385a16498b365b261b260b2b732753285b154b15471a6b0b690b4608130b31074baa087738580b3a8b2a0b260b2b732753285b154b182b1b781b351b251b051
private theorem box21995_10_gram121_checked : box21995_10_gram121.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram120_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram121_run (by decide +kernel)

private def box21995_10_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram120_right.bind (run row21995Orientation.signs 32 0xb0a6a096a076a6746072765276427042753274b142b1a0b140b1a091b781b481b4718471b4517451b460813074ba71baa19773858475a16480b361b260b2b732753254b1849154718451a6b091b0b690b46094608410b31074ba97b8a087738598b380b3a8b265b2a0b260b2b73285b174b154b182b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram122_run0 : Option (Grid 12) := box21995_10_gram122_run0Rows.map Grid.ofRows
private theorem box21995_10_gram122_run0_eq : (box21995_10_gram120_right.bind (run row21995Orientation.signs 32 0xb0a6a096a076a6746072765276427042753274b142b1a0b140b1a091b781b481b4718471b4517451b460813074ba71baa19773858475a16480b361b260b2b732753254b1849154718451a6b091b0b690b46094608410b31074ba97b8a087738598b380b3a8b265b2a0b260b2b73285b174b154b182b1b351b251b051)) = box21995_10_gram122_run0 := by decide +kernel

private def box21995_10_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram122_run0.bind (run row21995Orientation.signs 30 0xb0a6a096a076a6746072765276427042753274b142b1a0b140b1a091b781b481b4718471b4517451b460813074ba71baa19773858475a16480b361b2))).map Grid.toRows)
private def box21995_10_gram122_run32 : Option (Grid 12) := box21995_10_gram122_run32Rows.map Grid.ofRows
private theorem box21995_10_gram122_run32_eq : (box21995_10_gram122_run0.bind (run row21995Orientation.signs 30 0xb0a6a096a076a6746072765276427042753274b142b1a0b140b1a091b781b481b4718471b4517451b460813074ba71baa19773858475a16480b361b2)) = box21995_10_gram122_run32 := by decide +kernel

private theorem box21995_10_gram122_run : box21995_10_gram120_right.bind (run row21995Orientation.signs 62 0xb0a6a096a076a6746072765276427042753274b142b1a0b140b1a091b781b481b4718471b4517451b460813074ba71baa19773858475a16480b361b260b2b732753254b1849154718451a6b091b0b690b46094608410b31074ba97b8a087738598b380b3a8b265b2a0b260b2b73285b174b154b182b1b351b251b051) = box21995_10_gram122_run32 :=
  run_from_eq row21995Orientation.signs 32 30 0xb0a6a096a076a6746072765276427042753274b142b1a0b140b1a091b781b481b4718471b4517451b460813074ba71baa19773858475a16480b361b260b2b732753254b1849154718451a6b091b0b690b46094608410b31074ba97b8a087738598b380b3a8b265b2a0b260b2b73285b174b154b182b1b351b251b051 box21995_10_gram122_run0_eq (box21995_10_gram122_run32_eq)

def box21995_10_gram122 : Tree 12 := .close 62 0xb0a6a096a076a6746072765276427042753274b142b1a0b140b1a091b781b481b4718471b4517451b460813074ba71baa19773858475a16480b361b260b2b732753254b1849154718451a6b091b0b690b46094608410b31074ba97b8a087738598b380b3a8b265b2a0b260b2b73285b174b154b182b1b351b251b051
private theorem box21995_10_gram122_checked : box21995_10_gram122.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram120_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram122_run (by decide +kernel)

def box21995_10_gram120 : Tree 12 := .split 58 0x7385753285b173858153753285b173858153753285b173858153753285b1b4607385815360b2753285b1b781b6907385815360b270527532713285b1b6907385815360b2753285b1b6907385815360b2753285b1b6907385815360b2753285b1b690b7207120321081537053b251b05121505310 1 11 (106475233184721) box21995_10_gram121 box21995_10_gram122
private theorem box21995_10_gram120_checked : box21995_10_gram120.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram119_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram120_run box21995_10_gram120_left_eq box21995_10_gram120_right_eq box21995_10_gram121_checked box21995_10_gram122_checked

private def box21995_10_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram119_right.bind (run row21995Orientation.signs 32 0x738575327385753273857532b690738560b270527532b690738560b275327132b690738582b360b27532b69071203210738580537053b351b251b05121505310))).map Grid.toRows)
private def box21995_10_gram123_run0 : Option (Grid 12) := box21995_10_gram123_run0Rows.map Grid.ofRows
private theorem box21995_10_gram123_run0_eq : (box21995_10_gram119_right.bind (run row21995Orientation.signs 32 0x738575327385753273857532b690738560b270527532b690738560b275327132b690738582b360b27532b69071203210738580537053b351b251b05121505310)) = box21995_10_gram123_run0 := by decide +kernel

private theorem box21995_10_gram123_run : box21995_10_gram119_right.bind (run row21995Orientation.signs 32 0x738575327385753273857532b690738560b270527532b690738560b275327132b690738582b360b27532b69071203210738580537053b351b251b05121505310) = box21995_10_gram123_run0 :=
  box21995_10_gram123_run0_eq

private def box21995_10_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram123_run0 0 0 1 11 (106475233184721) false).map Grid.toRows)
private def box21995_10_gram123_left : Option (Grid 12) := box21995_10_gram123_leftRows.map Grid.ofRows
private theorem box21995_10_gram123_left_eq : splitChild? row21995Orientation.signs box21995_10_gram123_run0 0 0 1 11 (106475233184721) false = box21995_10_gram123_left := by decide +kernel

private def box21995_10_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram123_run0 0 0 1 11 (106475233184721) true).map Grid.toRows)
private def box21995_10_gram123_right : Option (Grid 12) := box21995_10_gram123_rightRows.map Grid.ofRows
private theorem box21995_10_gram123_right_eq : splitChild? row21995Orientation.signs box21995_10_gram123_run0 0 0 1 11 (106475233184721) true = box21995_10_gram123_right := by decide +kernel

private def box21995_10_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram123_left.bind (run row21995Orientation.signs 32 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1a891a091a6b091b0b690b460a0877385a16498b385b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051))).map Grid.toRows)
private def box21995_10_gram124_run0 : Option (Grid 12) := box21995_10_gram124_run0Rows.map Grid.ofRows
private theorem box21995_10_gram124_run0_eq : (box21995_10_gram123_left.bind (run row21995Orientation.signs 32 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1a891a091a6b091b0b690b460a0877385a16498b385b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051)) = box21995_10_gram124_run0 := by decide +kernel

private def box21995_10_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram124_run0.bind (run row21995Orientation.signs 32 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1))).map Grid.toRows)
private def box21995_10_gram124_run32 : Option (Grid 12) := box21995_10_gram124_run32Rows.map Grid.ofRows
private theorem box21995_10_gram124_run32_eq : (box21995_10_gram124_run0.bind (run row21995Orientation.signs 32 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1)) = box21995_10_gram124_run32 := by decide +kernel

private def box21995_10_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram124_run32.bind (run row21995Orientation.signs 16 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051))).map Grid.toRows)
private def box21995_10_gram124_run64 : Option (Grid 12) := box21995_10_gram124_run64Rows.map Grid.ofRows
private theorem box21995_10_gram124_run64_eq : (box21995_10_gram124_run32.bind (run row21995Orientation.signs 16 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051)) = box21995_10_gram124_run64 := by decide +kernel

private theorem box21995_10_gram124_run : box21995_10_gram123_left.bind (run row21995Orientation.signs 80 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1a891a091a6b091b0b690b460a0877385a16498b385b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051) = box21995_10_gram124_run64 :=
  run_from_eq row21995Orientation.signs 32 48 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1a891a091a6b091b0b690b460a0877385a16498b385b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051 box21995_10_gram124_run0_eq (run_from_eq row21995Orientation.signs 32 16 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1 box21995_10_gram124_run32_eq (box21995_10_gram124_run64_eq))

def box21995_10_gram124 : Tree 12 := .close 80 0xa096a674a064908360727642803276b174b142b140b1b781b4718271b4517051a6b0b46074ba71baa087a16461b2b732a0b140b1a891a091b78154717051a6b091b061b0b690b46074ba71baa187a0877385a164908361b2b732753254b140b1a891a091a6b091b0b690b460a0877385a16498b385b380b39083a8b261b260b27532a6b0b690b310a087738598b382b380b3a8b2a0b260b285b1b351b251b051
private theorem box21995_10_gram124_checked : box21995_10_gram124.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram123_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram124_run (by decide +kernel)

private def box21995_10_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram123_right.bind (run row21995Orientation.signs 32 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781a6b0b690b4608130a187a0877385a16498b385b380b3a8b261b260b2b7327532a6b091b0b690b310a087738585b382b380b3a8b2a0b260b27532b351b251b051))).map Grid.toRows)
private def box21995_10_gram125_run0 : Option (Grid 12) := box21995_10_gram125_run0Rows.map Grid.ofRows
private theorem box21995_10_gram125_run0_eq : (box21995_10_gram123_right.bind (run row21995Orientation.signs 32 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781a6b0b690b4608130a187a0877385a16498b385b380b3a8b261b260b2b7327532a6b091b0b690b310a087738585b382b380b3a8b2a0b260b27532b351b251b051)) = box21995_10_gram125_run0 := by decide +kernel

private def box21995_10_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram125_run0.bind (run row21995Orientation.signs 32 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781))).map Grid.toRows)
private def box21995_10_gram125_run32 : Option (Grid 12) := box21995_10_gram125_run32Rows.map Grid.ofRows
private theorem box21995_10_gram125_run32_eq : (box21995_10_gram125_run0.bind (run row21995Orientation.signs 32 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781)) = box21995_10_gram125_run32 := by decide +kernel

private def box21995_10_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram125_run32.bind (run row21995Orientation.signs 18 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a164))).map Grid.toRows)
private def box21995_10_gram125_run64 : Option (Grid 12) := box21995_10_gram125_run64Rows.map Grid.ofRows
private theorem box21995_10_gram125_run64_eq : (box21995_10_gram125_run32.bind (run row21995Orientation.signs 18 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a164)) = box21995_10_gram125_run64 := by decide +kernel

private theorem box21995_10_gram125_run : box21995_10_gram123_right.bind (run row21995Orientation.signs 82 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781a6b0b690b4608130a187a0877385a16498b385b380b3a8b261b260b2b7327532a6b091b0b690b310a087738585b382b380b3a8b2a0b260b27532b351b251b051) = box21995_10_gram125_run64 :=
  run_from_eq row21995Orientation.signs 32 50 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781a6b0b690b4608130a187a0877385a16498b385b380b3a8b261b260b2b7327532a6b091b0b690b310a087738585b382b380b3a8b2a0b260b27532b351b251b051 box21995_10_gram125_run0_eq (run_from_eq row21995Orientation.signs 32 18 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781 box21995_10_gram125_run32_eq (box21995_10_gram125_run64_eq))

def box21995_10_gram125 : Tree 12 := .close 82 0xa264a273a372a2b142b1b471a34174317321a6b0a1b0b69074ba71baa09773854375a16461b260b2b7327532a0b1a091b7819781547143519741a6b091b0b690b460946074ba71ba97b8a0877385a164908361b260b2b732753254b140b1a891a091b781a6b0b690b4608130a187a0877385a16498b385b380b3a8b261b260b2b7327532a6b091b0b690b310a087738585b382b380b3a8b2a0b260b27532b351b251b051
private theorem box21995_10_gram125_checked : box21995_10_gram125.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram123_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram125_run (by decide +kernel)

def box21995_10_gram123 : Tree 12 := .split 32 0x738575327385753273857532b690738560b270527532b690738560b275327132b690738582b360b27532b69071203210738580537053b351b251b05121505310 1 11 (106475233184721) box21995_10_gram124 box21995_10_gram125
private theorem box21995_10_gram123_checked : box21995_10_gram123.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram119_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram123_run box21995_10_gram123_left_eq box21995_10_gram123_right_eq box21995_10_gram124_checked box21995_10_gram125_checked

def box21995_10_gram119 : Tree 12 := .split 1 0x85b1 0 5 (180992528717309) box21995_10_gram120 box21995_10_gram123
private theorem box21995_10_gram119_checked : box21995_10_gram119.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram118_left = true :=
  Tree.checkToFrom_split_eq box21995_10_gram119_run box21995_10_gram119_left_eq box21995_10_gram119_right_eq box21995_10_gram120_checked box21995_10_gram123_checked

private def box21995_10_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram118_right.bind (run row21995Orientation.signs 4 0xb69098b3b351b051))).map Grid.toRows)
private def box21995_10_gram126_run0 : Option (Grid 12) := box21995_10_gram126_run0Rows.map Grid.ofRows
private theorem box21995_10_gram126_run0_eq : (box21995_10_gram118_right.bind (run row21995Orientation.signs 4 0xb69098b3b351b051)) = box21995_10_gram126_run0 := by decide +kernel

private theorem box21995_10_gram126_run : box21995_10_gram118_right.bind (run row21995Orientation.signs 4 0xb69098b3b351b051) = box21995_10_gram126_run0 :=
  box21995_10_gram126_run0_eq

private def box21995_10_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram126_run0 0 0 0 5 (180992528717309) false).map Grid.toRows)
private def box21995_10_gram126_left : Option (Grid 12) := box21995_10_gram126_leftRows.map Grid.ofRows
private theorem box21995_10_gram126_left_eq : splitChild? row21995Orientation.signs box21995_10_gram126_run0 0 0 0 5 (180992528717309) false = box21995_10_gram126_left := by decide +kernel

private def box21995_10_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram126_run0 0 0 0 5 (180992528717309) true).map Grid.toRows)
private def box21995_10_gram126_right : Option (Grid 12) := box21995_10_gram126_rightRows.map Grid.ofRows
private theorem box21995_10_gram126_right_eq : splitChild? row21995Orientation.signs box21995_10_gram126_run0 0 0 0 5 (180992528717309) true = box21995_10_gram126_right := by decide +kernel

private def box21995_10_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram126_left.bind (run row21995Orientation.signs 32 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba97b8a087738560b2b73275327132b781b690b460738560b27532713291b0b690b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310))).map Grid.toRows)
private def box21995_10_gram127_run0 : Option (Grid 12) := box21995_10_gram127_run0Rows.map Grid.ofRows
private theorem box21995_10_gram127_run0_eq : (box21995_10_gram126_left.bind (run row21995Orientation.signs 32 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba97b8a087738560b2b73275327132b781b690b460738560b27532713291b0b690b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310)) = box21995_10_gram127_run0 := by decide +kernel

private def box21995_10_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram127_run0.bind (run row21995Orientation.signs 32 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba))).map Grid.toRows)
private def box21995_10_gram127_run32 : Option (Grid 12) := box21995_10_gram127_run32Rows.map Grid.ofRows
private theorem box21995_10_gram127_run32_eq : (box21995_10_gram127_run0.bind (run row21995Orientation.signs 32 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba)) = box21995_10_gram127_run32 := by decide +kernel

private def box21995_10_gram127_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram127_run32.bind (run row21995Orientation.signs 10 0xa174a16474b1b781a6b0b4a074ba71baa197a097))).map Grid.toRows)
private def box21995_10_gram127_run64 : Option (Grid 12) := box21995_10_gram127_run64Rows.map Grid.ofRows
private theorem box21995_10_gram127_run64_eq : (box21995_10_gram127_run32.bind (run row21995Orientation.signs 10 0xa174a16474b1b781a6b0b4a074ba71baa197a097)) = box21995_10_gram127_run64 := by decide +kernel

private theorem box21995_10_gram127_run : box21995_10_gram126_left.bind (run row21995Orientation.signs 74 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba97b8a087738560b2b73275327132b781b690b460738560b27532713291b0b690b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310) = box21995_10_gram127_run64 :=
  run_from_eq row21995Orientation.signs 32 42 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba97b8a087738560b2b73275327132b781b690b460738560b27532713291b0b690b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310 box21995_10_gram127_run0_eq (run_from_eq row21995Orientation.signs 32 10 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba box21995_10_gram127_run32_eq (box21995_10_gram127_run64_eq))

def box21995_10_gram127 : Tree 12 := .close 74 0xa174a16474b1b781a6b0b4a074ba71baa197a097a0b471a4a164a064b781b7419741a6b0b4a0b46074baa197a097719461b29741b690b460946074ba97b8719460b27052b7327491b7819471b690b460946074ba97b8a087738560b2b73275327132b781b690b460738560b27532713291b0b690b72071203210738598b37053a8b2a0b260b27532b351b251b051325021505310
private theorem box21995_10_gram127_checked : box21995_10_gram127.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram126_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram127_run (by decide +kernel)

private def box21995_10_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram126_right.bind (run row21995Orientation.signs 29 0xb690b460946097b8738560b2705275327132b690738560b27532b6907385825360b27532b720712032107385908380537053b251b05121505310))).map Grid.toRows)
private def box21995_10_gram128_run0 : Option (Grid 12) := box21995_10_gram128_run0Rows.map Grid.ofRows
private theorem box21995_10_gram128_run0_eq : (box21995_10_gram126_right.bind (run row21995Orientation.signs 29 0xb690b460946097b8738560b2705275327132b690738560b27532b6907385825360b27532b720712032107385908380537053b251b05121505310)) = box21995_10_gram128_run0 := by decide +kernel

private theorem box21995_10_gram128_run : box21995_10_gram126_right.bind (run row21995Orientation.signs 29 0xb690b460946097b8738560b2705275327132b690738560b27532b6907385825360b27532b720712032107385908380537053b251b05121505310) = box21995_10_gram128_run0 :=
  box21995_10_gram128_run0_eq

private def box21995_10_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram128_run0 0 0 1 11 (112135199689581) false).map Grid.toRows)
private def box21995_10_gram128_left : Option (Grid 12) := box21995_10_gram128_leftRows.map Grid.ofRows
private theorem box21995_10_gram128_left_eq : splitChild? row21995Orientation.signs box21995_10_gram128_run0 0 0 1 11 (112135199689581) false = box21995_10_gram128_left := by decide +kernel

private def box21995_10_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21995Orientation.signs box21995_10_gram128_run0 0 0 1 11 (112135199689581) true).map Grid.toRows)
private def box21995_10_gram128_right : Option (Grid 12) := box21995_10_gram128_rightRows.map Grid.ofRows
private theorem box21995_10_gram128_right_eq : splitChild? row21995Orientation.signs box21995_10_gram128_run0 0 0 1 11 (112135199689581) true = box21995_10_gram128_right := by decide +kernel

private def box21995_10_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram128_left.bind (run row21995Orientation.signs 32 0x71a4a174a16474b1b781b471a6b0b4a074ba71baa197a0977194a164b732a0919741a6b0b690b460946074ba97b8a0877385a16498b385b380b3a8b261b260b2b732753240b1a6b091b0b690b460b720b310a087738585b382b380b3a8b2a0b260b2b351b251b051))).map Grid.toRows)
private def box21995_10_gram129_run0 : Option (Grid 12) := box21995_10_gram129_run0Rows.map Grid.ofRows
private theorem box21995_10_gram129_run0_eq : (box21995_10_gram128_left.bind (run row21995Orientation.signs 32 0x71a4a174a16474b1b781b471a6b0b4a074ba71baa197a0977194a164b732a0919741a6b0b690b460946074ba97b8a0877385a16498b385b380b3a8b261b260b2b732753240b1a6b091b0b690b460b720b310a087738585b382b380b3a8b2a0b260b2b351b251b051)) = box21995_10_gram129_run0 := by decide +kernel

private def box21995_10_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram129_run0.bind (run row21995Orientation.signs 20 0x71a4a174a16474b1b781b471a6b0b4a074ba71baa197a0977194a164b732a0919741a6b0b690b460))).map Grid.toRows)
private def box21995_10_gram129_run32 : Option (Grid 12) := box21995_10_gram129_run32Rows.map Grid.ofRows
private theorem box21995_10_gram129_run32_eq : (box21995_10_gram129_run0.bind (run row21995Orientation.signs 20 0x71a4a174a16474b1b781b471a6b0b4a074ba71baa197a0977194a164b732a0919741a6b0b690b460)) = box21995_10_gram129_run32 := by decide +kernel

private theorem box21995_10_gram129_run : box21995_10_gram128_left.bind (run row21995Orientation.signs 52 0x71a4a174a16474b1b781b471a6b0b4a074ba71baa197a0977194a164b732a0919741a6b0b690b460946074ba97b8a0877385a16498b385b380b3a8b261b260b2b732753240b1a6b091b0b690b460b720b310a087738585b382b380b3a8b2a0b260b2b351b251b051) = box21995_10_gram129_run32 :=
  run_from_eq row21995Orientation.signs 32 20 0x71a4a174a16474b1b781b471a6b0b4a074ba71baa197a0977194a164b732a0919741a6b0b690b460946074ba97b8a0877385a16498b385b380b3a8b261b260b2b732753240b1a6b091b0b690b460b720b310a087738585b382b380b3a8b2a0b260b2b351b251b051 box21995_10_gram129_run0_eq (box21995_10_gram129_run32_eq)

def box21995_10_gram129 : Tree 12 := .close 52 0x71a4a174a16474b1b781b471a6b0b4a074ba71baa197a0977194a164b732a0919741a6b0b690b460946074ba97b8a0877385a16498b385b380b3a8b261b260b2b732753240b1a6b091b0b690b460b720b310a087738585b382b380b3a8b2a0b260b2b351b251b051
private theorem box21995_10_gram129_checked : box21995_10_gram129.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram128_left = true :=
  Tree.checkToFrom_close_eq box21995_10_gram129_run (by decide +kernel)

private def box21995_10_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram128_right.bind (run row21995Orientation.signs 32 0xb783734242b14351b741b34143b0b4a0b46074ba73b8a097429654b140b1a0919471b451b7419741b690b460946074ba97b87194a16498b3928361b260b2b73240b15471a6b091b0b690b4609460b720b31074ba97b8a087738598b385b380b3a8b2a0b260b2b732753254b17491b351b251b05191b0))).map Grid.toRows)
private def box21995_10_gram130_run0 : Option (Grid 12) := box21995_10_gram130_run0Rows.map Grid.ofRows
private theorem box21995_10_gram130_run0_eq : (box21995_10_gram128_right.bind (run row21995Orientation.signs 32 0xb783734242b14351b741b34143b0b4a0b46074ba73b8a097429654b140b1a0919471b451b7419741b690b460946074ba97b87194a16498b3928361b260b2b73240b15471a6b091b0b690b4609460b720b31074ba97b8a087738598b385b380b3a8b2a0b260b2b732753254b17491b351b251b05191b0)) = box21995_10_gram130_run0 := by decide +kernel

private def box21995_10_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21995_10_gram130_run0.bind (run row21995Orientation.signs 27 0xb783734242b14351b741b34143b0b4a0b46074ba73b8a097429654b140b1a0919471b451b7419741b690b460946074ba97b87194a164))).map Grid.toRows)
private def box21995_10_gram130_run32 : Option (Grid 12) := box21995_10_gram130_run32Rows.map Grid.ofRows
private theorem box21995_10_gram130_run32_eq : (box21995_10_gram130_run0.bind (run row21995Orientation.signs 27 0xb783734242b14351b741b34143b0b4a0b46074ba73b8a097429654b140b1a0919471b451b7419741b690b460946074ba97b87194a164)) = box21995_10_gram130_run32 := by decide +kernel

private theorem box21995_10_gram130_run : box21995_10_gram128_right.bind (run row21995Orientation.signs 59 0xb783734242b14351b741b34143b0b4a0b46074ba73b8a097429654b140b1a0919471b451b7419741b690b460946074ba97b87194a16498b3928361b260b2b73240b15471a6b091b0b690b4609460b720b31074ba97b8a087738598b385b380b3a8b2a0b260b2b732753254b17491b351b251b05191b0) = box21995_10_gram130_run32 :=
  run_from_eq row21995Orientation.signs 32 27 0xb783734242b14351b741b34143b0b4a0b46074ba73b8a097429654b140b1a0919471b451b7419741b690b460946074ba97b87194a16498b3928361b260b2b73240b15471a6b091b0b690b4609460b720b31074ba97b8a087738598b385b380b3a8b2a0b260b2b732753254b17491b351b251b05191b0 box21995_10_gram130_run0_eq (box21995_10_gram130_run32_eq)

def box21995_10_gram130 : Tree 12 := .close 59 0xb783734242b14351b741b34143b0b4a0b46074ba73b8a097429654b140b1a0919471b451b7419741b690b460946074ba97b87194a16498b3928361b260b2b73240b15471a6b091b0b690b4609460b720b31074ba97b8a087738598b385b380b3a8b2a0b260b2b732753254b17491b351b251b05191b0
private theorem box21995_10_gram130_checked : box21995_10_gram130.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram128_right = true :=
  Tree.checkToFrom_close_eq box21995_10_gram130_run (by decide +kernel)

def box21995_10_gram128 : Tree 12 := .split 29 0xb690b460946097b8738560b2705275327132b690738560b27532b6907385825360b27532b720712032107385908380537053b251b05121505310 1 11 (112135199689581) box21995_10_gram129 box21995_10_gram130
private theorem box21995_10_gram128_checked : box21995_10_gram128.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram126_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram128_run box21995_10_gram128_left_eq box21995_10_gram128_right_eq box21995_10_gram129_checked box21995_10_gram130_checked

def box21995_10_gram126 : Tree 12 := .split 4 0xb69098b3b351b051 0 5 (180992528717309) box21995_10_gram127 box21995_10_gram128
private theorem box21995_10_gram126_checked : box21995_10_gram126.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram118_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram126_run box21995_10_gram126_left_eq box21995_10_gram126_right_eq box21995_10_gram127_checked box21995_10_gram128_checked

def box21995_10_gram118 : Tree 12 := .split 2 0x73855310 1 11 (109305216437151) box21995_10_gram119 box21995_10_gram126
theorem box21995_10_gram118_checked : box21995_10_gram118.checkToFrom row21995Orientation.signs (fun _ => false) box21995_10_gram110_right = true :=
  Tree.checkToFrom_split_eq box21995_10_gram118_run box21995_10_gram118_left_eq box21995_10_gram118_right_eq box21995_10_gram119_checked box21995_10_gram126_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
