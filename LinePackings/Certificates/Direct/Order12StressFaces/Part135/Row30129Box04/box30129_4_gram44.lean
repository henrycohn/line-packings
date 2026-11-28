module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box04.Bounds

/-! # Gram checks for row 30129 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_4_gram44_run : box30129_4_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram2_right

private def box30129_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram2_right 0 0 5 8 (-81027817457450) false).map Grid.toRows)
private def box30129_4_gram44_left : Option (Grid 12) := box30129_4_gram44_leftRows.map Grid.ofRows
private theorem box30129_4_gram44_left_eq : splitChild? row30129Orientation.signs box30129_4_gram2_right 0 0 5 8 (-81027817457450) false = box30129_4_gram44_left := by decide +kernel

private def box30129_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram2_right 0 0 5 8 (-81027817457450) true).map Grid.toRows)
private def box30129_4_gram44_right : Option (Grid 12) := box30129_4_gram44_rightRows.map Grid.ofRows
private theorem box30129_4_gram44_right_eq : splitChild? row30129Orientation.signs box30129_4_gram2_right 0 0 5 8 (-81027817457450) true = box30129_4_gram44_right := by decide +kernel

private def box30129_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram44_left.bind (run row30129Orientation.signs 8 0x85bab2a521a5ba85a28585baba8586b5))).map Grid.toRows)
private def box30129_4_gram45_run0 : Option (Grid 12) := box30129_4_gram45_run0Rows.map Grid.ofRows
private theorem box30129_4_gram45_run0_eq : (box30129_4_gram44_left.bind (run row30129Orientation.signs 8 0x85bab2a521a5ba85a28585baba8586b5)) = box30129_4_gram45_run0 := by decide +kernel

private theorem box30129_4_gram45_run : box30129_4_gram44_left.bind (run row30129Orientation.signs 8 0x85bab2a521a5ba85a28585baba8586b5) = box30129_4_gram45_run0 :=
  box30129_4_gram45_run0_eq

private def box30129_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram45_run0 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box30129_4_gram45_left : Option (Grid 12) := box30129_4_gram45_leftRows.map Grid.ofRows
private theorem box30129_4_gram45_left_eq : splitChild? row30129Orientation.signs box30129_4_gram45_run0 0 0 4 5 (68282247473649) false = box30129_4_gram45_left := by decide +kernel

private def box30129_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram45_run0 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box30129_4_gram45_right : Option (Grid 12) := box30129_4_gram45_rightRows.map Grid.ofRows
private theorem box30129_4_gram45_right_eq : splitChild? row30129Orientation.signs box30129_4_gram45_run0 0 0 4 5 (68282247473649) true = box30129_4_gram45_right := by decide +kernel

private def box30129_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram45_left.bind (run row30129Orientation.signs 6 0x9854549142b8b49542959154))).map Grid.toRows)
private def box30129_4_gram46_run0 : Option (Grid 12) := box30129_4_gram46_run0Rows.map Grid.ofRows
private theorem box30129_4_gram46_run0_eq : (box30129_4_gram45_left.bind (run row30129Orientation.signs 6 0x9854549142b8b49542959154)) = box30129_4_gram46_run0 := by decide +kernel

private theorem box30129_4_gram46_run : box30129_4_gram45_left.bind (run row30129Orientation.signs 6 0x9854549142b8b49542959154) = box30129_4_gram46_run0 :=
  box30129_4_gram46_run0_eq

private def box30129_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram46_run0 0 0 2 8 (-91713778142943) false).map Grid.toRows)
private def box30129_4_gram46_left : Option (Grid 12) := box30129_4_gram46_leftRows.map Grid.ofRows
private theorem box30129_4_gram46_left_eq : splitChild? row30129Orientation.signs box30129_4_gram46_run0 0 0 2 8 (-91713778142943) false = box30129_4_gram46_left := by decide +kernel

private def box30129_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram46_run0 0 0 2 8 (-91713778142943) true).map Grid.toRows)
private def box30129_4_gram46_right : Option (Grid 12) := box30129_4_gram46_rightRows.map Grid.ofRows
private theorem box30129_4_gram46_right_eq : splitChild? row30129Orientation.signs box30129_4_gram46_run0 0 0 2 8 (-91713778142943) true = box30129_4_gram46_right := by decide +kernel

private def box30129_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram46_left.bind (run row30129Orientation.signs 23 0xb84242b8b498b265b2849842654242b864b5b265b284925465b2b56242b8b498b284b254984264b842b8b4989842))).map Grid.toRows)
private def box30129_4_gram47_run0 : Option (Grid 12) := box30129_4_gram47_run0Rows.map Grid.ofRows
private theorem box30129_4_gram47_run0_eq : (box30129_4_gram46_left.bind (run row30129Orientation.signs 23 0xb84242b8b498b265b2849842654242b864b5b265b284925465b2b56242b8b498b284b254984264b842b8b4989842)) = box30129_4_gram47_run0 := by decide +kernel

private theorem box30129_4_gram47_run : box30129_4_gram46_left.bind (run row30129Orientation.signs 23 0xb84242b8b498b265b2849842654242b864b5b265b284925465b2b56242b8b498b284b254984264b842b8b4989842) = box30129_4_gram47_run0 :=
  box30129_4_gram47_run0_eq

def box30129_4_gram47 : Tree 12 := .close 23 0xb84242b8b498b265b2849842654242b864b5b265b284925465b2b56242b8b498b284b254984264b842b8b4989842
private theorem box30129_4_gram47_checked : box30129_4_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram46_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram47_run (by decide +kernel)

private def box30129_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram46_right.bind (run row30129Orientation.signs 7 0xb852854242b882b5b2a5a285b284))).map Grid.toRows)
private def box30129_4_gram48_run0 : Option (Grid 12) := box30129_4_gram48_run0Rows.map Grid.ofRows
private theorem box30129_4_gram48_run0_eq : (box30129_4_gram46_right.bind (run row30129Orientation.signs 7 0xb852854242b882b5b2a5a285b284)) = box30129_4_gram48_run0 := by decide +kernel

private theorem box30129_4_gram48_run : box30129_4_gram46_right.bind (run row30129Orientation.signs 7 0xb852854242b882b5b2a5a285b284) = box30129_4_gram48_run0 :=
  box30129_4_gram48_run0_eq

def box30129_4_gram48 : Tree 12 := .close 7 0xb852854242b882b5b2a5a285b284
private theorem box30129_4_gram48_checked : box30129_4_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram48_run (by decide +kernel)

def box30129_4_gram46 : Tree 12 := .split 6 0x9854549142b8b49542959154 2 8 (-91713778142943) box30129_4_gram47 box30129_4_gram48
private theorem box30129_4_gram46_checked : box30129_4_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram46_run box30129_4_gram46_left_eq box30129_4_gram46_right_eq box30129_4_gram47_checked box30129_4_gram48_checked

private def box30129_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram45_right.bind (run row30129Orientation.signs 7 0x42512194425142b8b48575949154))).map Grid.toRows)
private def box30129_4_gram49_run0 : Option (Grid 12) := box30129_4_gram49_run0Rows.map Grid.ofRows
private theorem box30129_4_gram49_run0_eq : (box30129_4_gram45_right.bind (run row30129Orientation.signs 7 0x42512194425142b8b48575949154)) = box30129_4_gram49_run0 := by decide +kernel

private theorem box30129_4_gram49_run : box30129_4_gram45_right.bind (run row30129Orientation.signs 7 0x42512194425142b8b48575949154) = box30129_4_gram49_run0 :=
  box30129_4_gram49_run0_eq

private def box30129_4_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram49_run0 0 0 2 8 (-91713778142943) false).map Grid.toRows)
private def box30129_4_gram49_left : Option (Grid 12) := box30129_4_gram49_leftRows.map Grid.ofRows
private theorem box30129_4_gram49_left_eq : splitChild? row30129Orientation.signs box30129_4_gram49_run0 0 0 2 8 (-91713778142943) false = box30129_4_gram49_left := by decide +kernel

private def box30129_4_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram49_run0 0 0 2 8 (-91713778142943) true).map Grid.toRows)
private def box30129_4_gram49_right : Option (Grid 12) := box30129_4_gram49_rightRows.map Grid.ofRows
private theorem box30129_4_gram49_right_eq : splitChild? row30129Orientation.signs box30129_4_gram49_run0 0 0 2 8 (-91713778142943) true = box30129_4_gram49_right := by decide +kernel

private def box30129_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram49_left.bind (run row30129Orientation.signs 8 0xb294b498984242513120219442b89852))).map Grid.toRows)
private def box30129_4_gram50_run0 : Option (Grid 12) := box30129_4_gram50_run0Rows.map Grid.ofRows
private theorem box30129_4_gram50_run0_eq : (box30129_4_gram49_left.bind (run row30129Orientation.signs 8 0xb294b498984242513120219442b89852)) = box30129_4_gram50_run0 := by decide +kernel

private theorem box30129_4_gram50_run : box30129_4_gram49_left.bind (run row30129Orientation.signs 8 0xb294b498984242513120219442b89852) = box30129_4_gram50_run0 :=
  box30129_4_gram50_run0_eq

private def box30129_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram50_run0 0 0 5 8 (-110410416425343) false).map Grid.toRows)
private def box30129_4_gram50_left : Option (Grid 12) := box30129_4_gram50_leftRows.map Grid.ofRows
private theorem box30129_4_gram50_left_eq : splitChild? row30129Orientation.signs box30129_4_gram50_run0 0 0 5 8 (-110410416425343) false = box30129_4_gram50_left := by decide +kernel

private def box30129_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram50_run0 0 0 5 8 (-110410416425343) true).map Grid.toRows)
private def box30129_4_gram50_right : Option (Grid 12) := box30129_4_gram50_rightRows.map Grid.ofRows
private theorem box30129_4_gram50_right_eq : splitChild? row30129Orientation.signs box30129_4_gram50_run0 0 0 5 8 (-110410416425343) true = box30129_4_gram50_right := by decide +kernel

private def box30129_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram50_left.bind (run row30129Orientation.signs 32 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5b2a5ba85a285b28486b265b2b1a261a2a682b06260323120321085ba42b8a6b5a2b5b2a5ba85a285b1942194b28485baa4b842b8b5a8b2a572a5ba85b485a285))).map Grid.toRows)
private def box30129_4_gram51_run0 : Option (Grid 12) := box30129_4_gram51_run0Rows.map Grid.ofRows
private theorem box30129_4_gram51_run0_eq : (box30129_4_gram50_left.bind (run row30129Orientation.signs 32 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5b2a5ba85a285b28486b265b2b1a261a2a682b06260323120321085ba42b8a6b5a2b5b2a5ba85a285b1942194b28485baa4b842b8b5a8b2a572a5ba85b485a285)) = box30129_4_gram51_run0 := by decide +kernel

private def box30129_4_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram51_run0.bind (run row30129Orientation.signs 32 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5))).map Grid.toRows)
private def box30129_4_gram51_run32 : Option (Grid 12) := box30129_4_gram51_run32Rows.map Grid.ofRows
private theorem box30129_4_gram51_run32_eq : (box30129_4_gram51_run0.bind (run row30129Orientation.signs 32 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5)) = box30129_4_gram51_run32 := by decide +kernel

private def box30129_4_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram51_run32.bind (run row30129Orientation.signs 13 0x6042407174517120721042b864b57195b26572a475647063a482))).map Grid.toRows)
private def box30129_4_gram51_run64 : Option (Grid 12) := box30129_4_gram51_run64Rows.map Grid.ofRows
private theorem box30129_4_gram51_run64_eq : (box30129_4_gram51_run32.bind (run row30129Orientation.signs 13 0x6042407174517120721042b864b57195b26572a475647063a482)) = box30129_4_gram51_run64 := by decide +kernel

private theorem box30129_4_gram51_run : box30129_4_gram50_left.bind (run row30129Orientation.signs 77 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5b2a5ba85a285b28486b265b2b1a261a2a682b06260323120321085ba42b8a6b5a2b5b2a5ba85a285b1942194b28485baa4b842b8b5a8b2a572a5ba85b485a285) = box30129_4_gram51_run64 :=
  run_from_eq row30129Orientation.signs 32 45 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5b2a5ba85a285b28486b265b2b1a261a2a682b06260323120321085ba42b8a6b5a2b5b2a5ba85a285b1942194b28485baa4b842b8b5a8b2a572a5ba85b485a285 box30129_4_gram51_run0_eq (run_from_eq row30129Orientation.signs 32 13 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5 box30129_4_gram51_run32_eq (box30129_4_gram51_run64_eq))

def box30129_4_gram51 : Tree 12 := .close 77 0x6042407174517120721042b864b57195b26572a475647063a48260527642654250b1645172306120321042b864b561b560b5b26572a4b284b1a26582a482b062b052603250b150213120321085ba61ba64b842b8a6b5a2b5a1b5b2a5ba85a285b28486b265b2b1a261a2a682b06260323120321085ba42b8a6b5a2b5b2a5ba85a285b1942194b28485baa4b842b8b5a8b2a572a5ba85b485a285
private theorem box30129_4_gram51_checked : box30129_4_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram51_run (by decide +kernel)

private def box30129_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram50_right.bind (run row30129Orientation.signs 32 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062b0529842603250213120321064b842b8b498b2652194b28486b265823120321042b8b185b26586b265822194b28486b242b8b284984242b8b2a572a5ba85a285))).map Grid.toRows)
private def box30129_4_gram52_run0 : Option (Grid 12) := box30129_4_gram52_run0Rows.map Grid.ofRows
private theorem box30129_4_gram52_run0_eq : (box30129_4_gram50_right.bind (run row30129Orientation.signs 32 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062b0529842603250213120321064b842b8b498b2652194b28486b265823120321042b8b185b26586b265822194b28486b242b8b284984242b8b2a572a5ba85a285)) = box30129_4_gram52_run0 := by decide +kernel

private def box30129_4_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram52_run0.bind (run row30129Orientation.signs 32 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062))).map Grid.toRows)
private def box30129_4_gram52_run32 : Option (Grid 12) := box30129_4_gram52_run32Rows.map Grid.ofRows
private theorem box30129_4_gram52_run32_eq : (box30129_4_gram52_run0.bind (run row30129Orientation.signs 32 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062)) = box30129_4_gram52_run32 := by decide +kernel

private def box30129_4_gram52_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram52_run32.bind (run row30129Orientation.signs 32 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194))).map Grid.toRows)
private def box30129_4_gram52_run64 : Option (Grid 12) := box30129_4_gram52_run64Rows.map Grid.ofRows
private theorem box30129_4_gram52_run64_eq : (box30129_4_gram52_run32.bind (run row30129Orientation.signs 32 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194)) = box30129_4_gram52_run64 := by decide +kernel

private def box30129_4_gram52_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram52_run64.bind (run row30129Orientation.signs 18 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b05290524052))).map Grid.toRows)
private def box30129_4_gram52_run96 : Option (Grid 12) := box30129_4_gram52_run96Rows.map Grid.ofRows
private theorem box30129_4_gram52_run96_eq : (box30129_4_gram52_run64.bind (run row30129Orientation.signs 18 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b05290524052)) = box30129_4_gram52_run96 := by decide +kernel

private theorem box30129_4_gram52_run : box30129_4_gram50_right.bind (run row30129Orientation.signs 114 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062b0529842603250213120321064b842b8b498b2652194b28486b265823120321042b8b185b26586b265822194b28486b242b8b284984242b8b2a572a5ba85a285) = box30129_4_gram52_run96 :=
  run_from_eq row30129Orientation.signs 32 82 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062b0529842603250213120321064b842b8b498b2652194b28486b265823120321042b8b185b26586b265822194b28486b242b8b284984242b8b2a572a5ba85a285 box30129_4_gram52_run0_eq (run_from_eq row30129Orientation.signs 32 50 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062 box30129_4_gram52_run32_eq (run_from_eq row30129Orientation.signs 32 18 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194 box30129_4_gram52_run64_eq (box30129_4_gram52_run96_eq)))

def box30129_4_gram52 : Tree 12 := .close 114 0xb790b750754090a7a9b5a0b5ba8550747054706360b2a982b562b0624062b0529052405298427642754250b164507230321042b864b5a2b560b5b265b194b28472547063b1a26582b482b562b0624062b05260524052504250b164b942b8ba85b265b194b284765486b2b1a26582b482b562b0624062b052a052605250b150213120321064b942b8b49864b5a2b5ba85b265b1942194b28486b2b1a296826582b562b062b0529842603250213120321064b842b8b498b2652194b28486b265823120321042b8b185b26586b265822194b28486b242b8b284984242b8b2a572a5ba85a285
private theorem box30129_4_gram52_checked : box30129_4_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram52_run (by decide +kernel)

def box30129_4_gram50 : Tree 12 := .split 8 0xb294b498984242513120219442b89852 5 8 (-110410416425343) box30129_4_gram51 box30129_4_gram52
private theorem box30129_4_gram50_checked : box30129_4_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram49_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram50_run box30129_4_gram50_left_eq box30129_4_gram50_right_eq box30129_4_gram51_checked box30129_4_gram52_checked

private def box30129_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram49_right.bind (run row30129Orientation.signs 18 0xb56465826482b56264b8b49882b5b28486b29842425142b882b52194b28442b8b2a5a285))).map Grid.toRows)
private def box30129_4_gram53_run0 : Option (Grid 12) := box30129_4_gram53_run0Rows.map Grid.ofRows
private theorem box30129_4_gram53_run0_eq : (box30129_4_gram49_right.bind (run row30129Orientation.signs 18 0xb56465826482b56264b8b49882b5b28486b29842425142b882b52194b28442b8b2a5a285)) = box30129_4_gram53_run0 := by decide +kernel

private theorem box30129_4_gram53_run : box30129_4_gram49_right.bind (run row30129Orientation.signs 18 0xb56465826482b56264b8b49882b5b28486b29842425142b882b52194b28442b8b2a5a285) = box30129_4_gram53_run0 :=
  box30129_4_gram53_run0_eq

def box30129_4_gram53 : Tree 12 := .close 18 0xb56465826482b56264b8b49882b5b28486b29842425142b882b52194b28442b8b2a5a285
private theorem box30129_4_gram53_checked : box30129_4_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram49_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram53_run (by decide +kernel)

def box30129_4_gram49 : Tree 12 := .split 7 0x42512194425142b8b48575949154 2 8 (-91713778142943) box30129_4_gram50 box30129_4_gram53
private theorem box30129_4_gram49_checked : box30129_4_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram49_run box30129_4_gram49_left_eq box30129_4_gram49_right_eq box30129_4_gram50_checked box30129_4_gram53_checked

def box30129_4_gram45 : Tree 12 := .split 8 0x85bab2a521a5ba85a28585baba8586b5 4 5 (68282247473649) box30129_4_gram46 box30129_4_gram49
private theorem box30129_4_gram45_checked : box30129_4_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram45_run box30129_4_gram45_left_eq box30129_4_gram45_right_eq box30129_4_gram46_checked box30129_4_gram49_checked

private theorem box30129_4_gram54_run : box30129_4_gram44_right.bind (run row30129Orientation.signs 0 0x0) = box30129_4_gram44_right :=
  run_from_zero row30129Orientation.signs 0 box30129_4_gram44_right

private def box30129_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram44_right 0 0 4 5 (68282247473649) false).map Grid.toRows)
private def box30129_4_gram54_left : Option (Grid 12) := box30129_4_gram54_leftRows.map Grid.ofRows
private theorem box30129_4_gram54_left_eq : splitChild? row30129Orientation.signs box30129_4_gram44_right 0 0 4 5 (68282247473649) false = box30129_4_gram54_left := by decide +kernel

private def box30129_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram44_right 0 0 4 5 (68282247473649) true).map Grid.toRows)
private def box30129_4_gram54_right : Option (Grid 12) := box30129_4_gram54_rightRows.map Grid.ofRows
private theorem box30129_4_gram54_right_eq : splitChild? row30129Orientation.signs box30129_4_gram44_right 0 0 4 5 (68282247473649) true = box30129_4_gram54_right := by decide +kernel

private def box30129_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram54_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754))).map Grid.toRows)
private def box30129_4_gram55_run0 : Option (Grid 12) := box30129_4_gram55_run0Rows.map Grid.ofRows
private theorem box30129_4_gram55_run0_eq : (box30129_4_gram54_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754)) = box30129_4_gram55_run0 := by decide +kernel

private theorem box30129_4_gram55_run : box30129_4_gram54_left.bind (run row30129Orientation.signs 9 0xb784b754875474b954b9b495b4857594b754) = box30129_4_gram55_run0 :=
  box30129_4_gram55_run0_eq

def box30129_4_gram55 : Tree 12 := .close 9 0xb784b754875474b954b9b495b4857594b754
private theorem box30129_4_gram55_checked : box30129_4_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram55_run (by decide +kernel)

private def box30129_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram54_right.bind (run row30129Orientation.signs 2 0xb4959154))).map Grid.toRows)
private def box30129_4_gram56_run0 : Option (Grid 12) := box30129_4_gram56_run0Rows.map Grid.ofRows
private theorem box30129_4_gram56_run0_eq : (box30129_4_gram54_right.bind (run row30129Orientation.signs 2 0xb4959154)) = box30129_4_gram56_run0 := by decide +kernel

private theorem box30129_4_gram56_run : box30129_4_gram54_right.bind (run row30129Orientation.signs 2 0xb4959154) = box30129_4_gram56_run0 :=
  box30129_4_gram56_run0_eq

private def box30129_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram56_run0 0 0 2 8 (-91713778142943) false).map Grid.toRows)
private def box30129_4_gram56_left : Option (Grid 12) := box30129_4_gram56_leftRows.map Grid.ofRows
private theorem box30129_4_gram56_left_eq : splitChild? row30129Orientation.signs box30129_4_gram56_run0 0 0 2 8 (-91713778142943) false = box30129_4_gram56_left := by decide +kernel

private def box30129_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram56_run0 0 0 2 8 (-91713778142943) true).map Grid.toRows)
private def box30129_4_gram56_right : Option (Grid 12) := box30129_4_gram56_rightRows.map Grid.ofRows
private theorem box30129_4_gram56_right_eq : splitChild? row30129Orientation.signs box30129_4_gram56_run0 0 0 2 8 (-91713778142943) true = box30129_4_gram56_right := by decide +kernel

private def box30129_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram56_left.bind (run row30129Orientation.signs 7 0x6582425186b5658286b565828652))).map Grid.toRows)
private def box30129_4_gram57_run0 : Option (Grid 12) := box30129_4_gram57_run0Rows.map Grid.ofRows
private theorem box30129_4_gram57_run0_eq : (box30129_4_gram56_left.bind (run row30129Orientation.signs 7 0x6582425186b5658286b565828652)) = box30129_4_gram57_run0 := by decide +kernel

private theorem box30129_4_gram57_run : box30129_4_gram56_left.bind (run row30129Orientation.signs 7 0x6582425186b5658286b565828652) = box30129_4_gram57_run0 :=
  box30129_4_gram57_run0_eq

private def box30129_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram57_run0 0 0 5 8 (-49466378692680) false).map Grid.toRows)
private def box30129_4_gram57_left : Option (Grid 12) := box30129_4_gram57_leftRows.map Grid.ofRows
private theorem box30129_4_gram57_left_eq : splitChild? row30129Orientation.signs box30129_4_gram57_run0 0 0 5 8 (-49466378692680) false = box30129_4_gram57_left := by decide +kernel

private def box30129_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram57_run0 0 0 5 8 (-49466378692680) true).map Grid.toRows)
private def box30129_4_gram57_right : Option (Grid 12) := box30129_4_gram57_rightRows.map Grid.ofRows
private theorem box30129_4_gram57_right_eq : splitChild? row30129Orientation.signs box30129_4_gram57_run0 0 0 5 8 (-49466378692680) true = box30129_4_gram57_right := by decide +kernel

private def box30129_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram57_left.bind (run row30129Orientation.signs 14 0x86b52194a6826582a65264b842b886b5ba85b485b285a285b2656582))).map Grid.toRows)
private def box30129_4_gram58_run0 : Option (Grid 12) := box30129_4_gram58_run0Rows.map Grid.ofRows
private theorem box30129_4_gram58_run0_eq : (box30129_4_gram57_left.bind (run row30129Orientation.signs 14 0x86b52194a6826582a65264b842b886b5ba85b485b285a285b2656582)) = box30129_4_gram58_run0 := by decide +kernel

private theorem box30129_4_gram58_run : box30129_4_gram57_left.bind (run row30129Orientation.signs 14 0x86b52194a6826582a65264b842b886b5ba85b485b285a285b2656582) = box30129_4_gram58_run0 :=
  box30129_4_gram58_run0_eq

private def box30129_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram58_run0 0 0 4 5 (91174383340237) false).map Grid.toRows)
private def box30129_4_gram58_left : Option (Grid 12) := box30129_4_gram58_leftRows.map Grid.ofRows
private theorem box30129_4_gram58_left_eq : splitChild? row30129Orientation.signs box30129_4_gram58_run0 0 0 4 5 (91174383340237) false = box30129_4_gram58_left := by decide +kernel

private def box30129_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_4_gram58_run0 0 0 4 5 (91174383340237) true).map Grid.toRows)
private def box30129_4_gram58_right : Option (Grid 12) := box30129_4_gram58_rightRows.map Grid.ofRows
private theorem box30129_4_gram58_right_eq : splitChild? row30129Orientation.signs box30129_4_gram58_run0 0 0 4 5 (91174383340237) true = box30129_4_gram58_right := by decide +kernel

private def box30129_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram58_left.bind (run row30129Orientation.signs 3 0x428585424251))).map Grid.toRows)
private def box30129_4_gram59_run0 : Option (Grid 12) := box30129_4_gram59_run0Rows.map Grid.ofRows
private theorem box30129_4_gram59_run0_eq : (box30129_4_gram58_left.bind (run row30129Orientation.signs 3 0x428585424251)) = box30129_4_gram59_run0 := by decide +kernel

private theorem box30129_4_gram59_run : box30129_4_gram58_left.bind (run row30129Orientation.signs 3 0x428585424251) = box30129_4_gram59_run0 :=
  box30129_4_gram59_run0_eq

def box30129_4_gram59 : Tree 12 := .close 3 0x428585424251
private theorem box30129_4_gram59_checked : box30129_4_gram59.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram58_left = true :=
  Tree.checkToFrom_close_eq box30129_4_gram59_run (by decide +kernel)

private def box30129_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram58_right.bind (run row30129Orientation.signs 30 0x6541612061ba6498b198819596856485b1849854605464929682406281526052984261424051502142b864b5b48581a4219498549154645250424251))).map Grid.toRows)
private def box30129_4_gram60_run0 : Option (Grid 12) := box30129_4_gram60_run0Rows.map Grid.ofRows
private theorem box30129_4_gram60_run0_eq : (box30129_4_gram58_right.bind (run row30129Orientation.signs 30 0x6541612061ba6498b198819596856485b1849854605464929682406281526052984261424051502142b864b5b48581a4219498549154645250424251)) = box30129_4_gram60_run0 := by decide +kernel

private theorem box30129_4_gram60_run : box30129_4_gram58_right.bind (run row30129Orientation.signs 30 0x6541612061ba6498b198819596856485b1849854605464929682406281526052984261424051502142b864b5b48581a4219498549154645250424251) = box30129_4_gram60_run0 :=
  box30129_4_gram60_run0_eq

def box30129_4_gram60 : Tree 12 := .close 30 0x6541612061ba6498b198819596856485b1849854605464929682406281526052984261424051502142b864b5b48581a4219498549154645250424251
private theorem box30129_4_gram60_checked : box30129_4_gram60.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram58_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram60_run (by decide +kernel)

def box30129_4_gram58 : Tree 12 := .split 14 0x86b52194a6826582a65264b842b886b5ba85b485b285a285b2656582 4 5 (91174383340237) box30129_4_gram59 box30129_4_gram60
private theorem box30129_4_gram58_checked : box30129_4_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram57_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram58_run box30129_4_gram58_left_eq box30129_4_gram58_right_eq box30129_4_gram59_checked box30129_4_gram60_checked

private def box30129_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram57_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652))).map Grid.toRows)
private def box30129_4_gram61_run0 : Option (Grid 12) := box30129_4_gram61_run0Rows.map Grid.ofRows
private theorem box30129_4_gram61_run0_eq : (box30129_4_gram57_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652)) = box30129_4_gram61_run0 := by decide +kernel

private theorem box30129_4_gram61_run : box30129_4_gram57_right.bind (run row30129Orientation.signs 5 0x865265b886b565828652) = box30129_4_gram61_run0 :=
  box30129_4_gram61_run0_eq

def box30129_4_gram61 : Tree 12 := .close 5 0x865265b886b565828652
private theorem box30129_4_gram61_checked : box30129_4_gram61.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram61_run (by decide +kernel)

def box30129_4_gram57 : Tree 12 := .split 7 0x6582425186b5658286b565828652 5 8 (-49466378692680) box30129_4_gram58 box30129_4_gram61
private theorem box30129_4_gram57_checked : box30129_4_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box30129_4_gram57_run box30129_4_gram57_left_eq box30129_4_gram57_right_eq box30129_4_gram58_checked box30129_4_gram61_checked

private def box30129_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram56_right.bind (run row30129Orientation.signs 32 0xb842425154b842b8b498b265b28465829842854242b8b49886b5b2652194658298424251984142b886b5b2656582815286b581a421946582425142b886b5b2652194658286b56582425142b886b5658286b5b2856582))).map Grid.toRows)
private def box30129_4_gram62_run0 : Option (Grid 12) := box30129_4_gram62_run0Rows.map Grid.ofRows
private theorem box30129_4_gram62_run0_eq : (box30129_4_gram56_right.bind (run row30129Orientation.signs 32 0xb842425154b842b8b498b265b28465829842854242b8b49886b5b2652194658298424251984142b886b5b2656582815286b581a421946582425142b886b5b2652194658286b56582425142b886b5658286b5b2856582)) = box30129_4_gram62_run0 := by decide +kernel

private def box30129_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_4_gram62_run0.bind (run row30129Orientation.signs 11 0xb842425154b842b8b498b265b28465829842854242b8))).map Grid.toRows)
private def box30129_4_gram62_run32 : Option (Grid 12) := box30129_4_gram62_run32Rows.map Grid.ofRows
private theorem box30129_4_gram62_run32_eq : (box30129_4_gram62_run0.bind (run row30129Orientation.signs 11 0xb842425154b842b8b498b265b28465829842854242b8)) = box30129_4_gram62_run32 := by decide +kernel

private theorem box30129_4_gram62_run : box30129_4_gram56_right.bind (run row30129Orientation.signs 43 0xb842425154b842b8b498b265b28465829842854242b8b49886b5b2652194658298424251984142b886b5b2656582815286b581a421946582425142b886b5b2652194658286b56582425142b886b5658286b5b2856582) = box30129_4_gram62_run32 :=
  run_from_eq row30129Orientation.signs 32 11 0xb842425154b842b8b498b265b28465829842854242b8b49886b5b2652194658298424251984142b886b5b2656582815286b581a421946582425142b886b5b2652194658286b56582425142b886b5658286b5b2856582 box30129_4_gram62_run0_eq (box30129_4_gram62_run32_eq)

def box30129_4_gram62 : Tree 12 := .close 43 0xb842425154b842b8b498b265b28465829842854242b8b49886b5b2652194658298424251984142b886b5b2656582815286b581a421946582425142b886b5b2652194658286b56582425142b886b5658286b5b2856582
private theorem box30129_4_gram62_checked : box30129_4_gram62.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram56_right = true :=
  Tree.checkToFrom_close_eq box30129_4_gram62_run (by decide +kernel)

def box30129_4_gram56 : Tree 12 := .split 2 0xb4959154 2 8 (-91713778142943) box30129_4_gram57 box30129_4_gram62
private theorem box30129_4_gram56_checked : box30129_4_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram56_run box30129_4_gram56_left_eq box30129_4_gram56_right_eq box30129_4_gram57_checked box30129_4_gram62_checked

def box30129_4_gram54 : Tree 12 := .split 0 0x0 4 5 (68282247473649) box30129_4_gram55 box30129_4_gram56
private theorem box30129_4_gram54_checked : box30129_4_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram54_run box30129_4_gram54_left_eq box30129_4_gram54_right_eq box30129_4_gram55_checked box30129_4_gram56_checked

def box30129_4_gram44 : Tree 12 := .split 0 0x0 5 8 (-81027817457450) box30129_4_gram45 box30129_4_gram54
theorem box30129_4_gram44_checked : box30129_4_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_4_gram44_run box30129_4_gram44_left_eq box30129_4_gram44_right_eq box30129_4_gram45_checked box30129_4_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
