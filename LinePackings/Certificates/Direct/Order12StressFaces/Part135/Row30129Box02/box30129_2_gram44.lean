module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box02.Bounds

/-! # Gram checks for row 30129 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_2_gram44_run : box30129_2_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram2_right

private def box30129_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram2_right 0 0 5 8 (-79768569778822) false).map Grid.toRows)
private def box30129_2_gram44_left : Option (Grid 12) := box30129_2_gram44_leftRows.map Grid.ofRows
private theorem box30129_2_gram44_left_eq : splitChild? row30129Orientation.signs box30129_2_gram2_right 0 0 5 8 (-79768569778822) false = box30129_2_gram44_left := by decide +kernel

private def box30129_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram2_right 0 0 5 8 (-79768569778822) true).map Grid.toRows)
private def box30129_2_gram44_right : Option (Grid 12) := box30129_2_gram44_rightRows.map Grid.ofRows
private theorem box30129_2_gram44_right_eq : splitChild? row30129Orientation.signs box30129_2_gram2_right 0 0 5 8 (-79768569778822) true = box30129_2_gram44_right := by decide +kernel

private def box30129_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram44_left.bind (run row30129Orientation.signs 7 0xb2a5a28585baba8585baba8586b5))).map Grid.toRows)
private def box30129_2_gram45_run0 : Option (Grid 12) := box30129_2_gram45_run0Rows.map Grid.ofRows
private theorem box30129_2_gram45_run0_eq : (box30129_2_gram44_left.bind (run row30129Orientation.signs 7 0xb2a5a28585baba8585baba8586b5)) = box30129_2_gram45_run0 := by decide +kernel

private theorem box30129_2_gram45_run : box30129_2_gram44_left.bind (run row30129Orientation.signs 7 0xb2a5a28585baba8585baba8586b5) = box30129_2_gram45_run0 :=
  box30129_2_gram45_run0_eq

private def box30129_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram45_run0 0 0 4 5 (66588335732533) false).map Grid.toRows)
private def box30129_2_gram45_left : Option (Grid 12) := box30129_2_gram45_leftRows.map Grid.ofRows
private theorem box30129_2_gram45_left_eq : splitChild? row30129Orientation.signs box30129_2_gram45_run0 0 0 4 5 (66588335732533) false = box30129_2_gram45_left := by decide +kernel

private def box30129_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram45_run0 0 0 4 5 (66588335732533) true).map Grid.toRows)
private def box30129_2_gram45_right : Option (Grid 12) := box30129_2_gram45_rightRows.map Grid.ofRows
private theorem box30129_2_gram45_right_eq : splitChild? row30129Orientation.signs box30129_2_gram45_run0 0 0 4 5 (66588335732533) true = box30129_2_gram45_right := by decide +kernel

private def box30129_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram45_left.bind (run row30129Orientation.signs 20 0xa4b842b8a2b5b284b25442b8b498b25491549842549142b89854b2549154549142b8b49542959154))).map Grid.toRows)
private def box30129_2_gram46_run0 : Option (Grid 12) := box30129_2_gram46_run0Rows.map Grid.ofRows
private theorem box30129_2_gram46_run0_eq : (box30129_2_gram45_left.bind (run row30129Orientation.signs 20 0xa4b842b8a2b5b284b25442b8b498b25491549842549142b89854b2549154549142b8b49542959154)) = box30129_2_gram46_run0 := by decide +kernel

private theorem box30129_2_gram46_run : box30129_2_gram45_left.bind (run row30129Orientation.signs 20 0xa4b842b8a2b5b284b25442b8b498b25491549842549142b89854b2549154549142b8b49542959154) = box30129_2_gram46_run0 :=
  box30129_2_gram46_run0_eq

private def box30129_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram46_run0 0 0 2 8 (-88882288865599) false).map Grid.toRows)
private def box30129_2_gram46_left : Option (Grid 12) := box30129_2_gram46_leftRows.map Grid.ofRows
private theorem box30129_2_gram46_left_eq : splitChild? row30129Orientation.signs box30129_2_gram46_run0 0 0 2 8 (-88882288865599) false = box30129_2_gram46_left := by decide +kernel

private def box30129_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram46_run0 0 0 2 8 (-88882288865599) true).map Grid.toRows)
private def box30129_2_gram46_right : Option (Grid 12) := box30129_2_gram46_rightRows.map Grid.ofRows
private theorem box30129_2_gram46_right_eq : splitChild? row30129Orientation.signs box30129_2_gram46_run0 0 0 2 8 (-88882288865599) true = box30129_2_gram46_right := by decide +kernel

private def box30129_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram46_left.bind (run row30129Orientation.signs 20 0xba54ba82a482b56242b8b498a4b5a2b5ba85b265b284a2546582a482b562984242b8a2b5b28486b2))).map Grid.toRows)
private def box30129_2_gram47_run0 : Option (Grid 12) := box30129_2_gram47_run0Rows.map Grid.ofRows
private theorem box30129_2_gram47_run0_eq : (box30129_2_gram46_left.bind (run row30129Orientation.signs 20 0xba54ba82a482b56242b8b498a4b5a2b5ba85b265b284a2546582a482b562984242b8a2b5b28486b2)) = box30129_2_gram47_run0 := by decide +kernel

private theorem box30129_2_gram47_run : box30129_2_gram46_left.bind (run row30129Orientation.signs 20 0xba54ba82a482b56242b8b498a4b5a2b5ba85b265b284a2546582a482b562984242b8a2b5b28486b2) = box30129_2_gram47_run0 :=
  box30129_2_gram47_run0_eq

def box30129_2_gram47 : Tree 12 := .close 20 0xba54ba82a482b56242b8b498a4b5a2b5ba85b265b284a2546582a482b562984242b8a2b5b28486b2
private theorem box30129_2_gram47_checked : box30129_2_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram46_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram47_run (by decide +kernel)

private def box30129_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram46_right.bind (run row30129Orientation.signs 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491))).map Grid.toRows)
private def box30129_2_gram48_run0 : Option (Grid 12) := box30129_2_gram48_run0Rows.map Grid.ofRows
private theorem box30129_2_gram48_run0_eq : (box30129_2_gram46_right.bind (run row30129Orientation.signs 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491)) = box30129_2_gram48_run0 := by decide +kernel

private theorem box30129_2_gram48_run : box30129_2_gram46_right.bind (run row30129Orientation.signs 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491) = box30129_2_gram48_run0 :=
  box30129_2_gram48_run0_eq

def box30129_2_gram48 : Tree 12 := .close 11 0xb2a8a2b582b5b2a5a285b284ba54b582b482a4825491
private theorem box30129_2_gram48_checked : box30129_2_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram46_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram48_run (by decide +kernel)

def box30129_2_gram46 : Tree 12 := .split 20 0xa4b842b8a2b5b284b25442b8b498b25491549842549142b89854b2549154549142b8b49542959154 2 8 (-88882288865599) box30129_2_gram47 box30129_2_gram48
private theorem box30129_2_gram46_checked : box30129_2_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram46_run box30129_2_gram46_left_eq box30129_2_gram46_right_eq box30129_2_gram47_checked box30129_2_gram48_checked

private def box30129_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram45_right.bind (run row30129Orientation.signs 3 0xb48575949154))).map Grid.toRows)
private def box30129_2_gram49_run0 : Option (Grid 12) := box30129_2_gram49_run0Rows.map Grid.ofRows
private theorem box30129_2_gram49_run0_eq : (box30129_2_gram45_right.bind (run row30129Orientation.signs 3 0xb48575949154)) = box30129_2_gram49_run0 := by decide +kernel

private theorem box30129_2_gram49_run : box30129_2_gram45_right.bind (run row30129Orientation.signs 3 0xb48575949154) = box30129_2_gram49_run0 :=
  box30129_2_gram49_run0_eq

private def box30129_2_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram49_run0 0 0 2 8 (-88882288865599) false).map Grid.toRows)
private def box30129_2_gram49_left : Option (Grid 12) := box30129_2_gram49_leftRows.map Grid.ofRows
private theorem box30129_2_gram49_left_eq : splitChild? row30129Orientation.signs box30129_2_gram49_run0 0 0 2 8 (-88882288865599) false = box30129_2_gram49_left := by decide +kernel

private def box30129_2_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram49_run0 0 0 2 8 (-88882288865599) true).map Grid.toRows)
private def box30129_2_gram49_right : Option (Grid 12) := box30129_2_gram49_rightRows.map Grid.ofRows
private theorem box30129_2_gram49_right_eq : splitChild? row30129Orientation.signs box30129_2_gram49_run0 0 0 2 8 (-88882288865599) true = box30129_2_gram49_right := by decide +kernel

private def box30129_2_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram49_left.bind (run row30129Orientation.signs 32 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b842b8ba85b2652194b28486b26582b562312085ba42b8ba85b2652194b28486b26582b56242b872a5b28486b242b8a2b5b284b498b29498424251219442b89852))).map Grid.toRows)
private def box30129_2_gram50_run0 : Option (Grid 12) := box30129_2_gram50_run0Rows.map Grid.ofRows
private theorem box30129_2_gram50_run0_eq : (box30129_2_gram49_left.bind (run row30129Orientation.signs 32 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b842b8ba85b2652194b28486b26582b562312085ba42b8ba85b2652194b28486b26582b56242b872a5b28486b242b8a2b5b284b498b29498424251219442b89852)) = box30129_2_gram50_run0 := by decide +kernel

private def box30129_2_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram50_run0.bind (run row30129Orientation.signs 32 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b8))).map Grid.toRows)
private def box30129_2_gram50_run32 : Option (Grid 12) := box30129_2_gram50_run32Rows.map Grid.ofRows
private theorem box30129_2_gram50_run32_eq : (box30129_2_gram50_run0.bind (run row30129Orientation.signs 32 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b8)) = box30129_2_gram50_run32 := by decide +kernel

private def box30129_2_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram50_run32.bind (run row30129Orientation.signs 32 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654))).map Grid.toRows)
private def box30129_2_gram50_run64 : Option (Grid 12) := box30129_2_gram50_run64Rows.map Grid.ofRows
private theorem box30129_2_gram50_run64_eq : (box30129_2_gram50_run32.bind (run row30129Orientation.signs 32 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654)) = box30129_2_gram50_run64 := by decide +kernel

private def box30129_2_gram50_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram50_run64.bind (run row30129Orientation.signs 30 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b17230))).map Grid.toRows)
private def box30129_2_gram50_run96 : Option (Grid 12) := box30129_2_gram50_run96Rows.map Grid.ofRows
private theorem box30129_2_gram50_run96_eq : (box30129_2_gram50_run64.bind (run row30129Orientation.signs 30 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b17230)) = box30129_2_gram50_run96 := by decide +kernel

private theorem box30129_2_gram50_run : box30129_2_gram49_left.bind (run row30129Orientation.signs 126 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b842b8ba85b2652194b28486b26582b562312085ba42b8ba85b2652194b28486b26582b56242b872a5b28486b242b8a2b5b284b498b29498424251219442b89852) = box30129_2_gram50_run96 :=
  run_from_eq row30129Orientation.signs 32 94 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b842b8ba85b2652194b28486b26582b562312085ba42b8ba85b2652194b28486b26582b56242b872a5b28486b242b8a2b5b284b498b29498424251219442b89852 box30129_2_gram50_run0_eq (run_from_eq row30129Orientation.signs 32 62 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b8 box30129_2_gram50_run32_eq (run_from_eq row30129Orientation.signs 32 30 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654 box30129_2_gram50_run64_eq (box30129_2_gram50_run96_eq)))

def box30129_2_gram50 : Tree 12 := .close 126 0x509770955074706340629052405276427542904250416450723042b864b560b5b265b2847254706350b26582b562b0624062b0524052764250b1723064b942b8b49864b560b5b265b194b2847254706386b296826582b562b062b052984276425042603250b1321085ba64b942b8b49864b5ba85b265b194b2847654725486b296826582b562b0624062b05298426032502172303120321085ba64b942b8b49864b5ba85b2652194b28486b296826582b56298423120321085ba64b842b8ba85b2652194b28486b26582b562312085ba42b8ba85b2652194b28486b26582b56242b872a5b28486b242b8a2b5b284b498b29498424251219442b89852
private theorem box30129_2_gram50_checked : box30129_2_gram50.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram49_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram50_run (by decide +kernel)

private def box30129_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram49_right.bind (run row30129Orientation.signs 21 0x5241542142b8b29882b598b42194b2849842425142b8b49882b52194b2849842425142b8b2a521a5a285))).map Grid.toRows)
private def box30129_2_gram51_run0 : Option (Grid 12) := box30129_2_gram51_run0Rows.map Grid.ofRows
private theorem box30129_2_gram51_run0_eq : (box30129_2_gram49_right.bind (run row30129Orientation.signs 21 0x5241542142b8b29882b598b42194b2849842425142b8b49882b52194b2849842425142b8b2a521a5a285)) = box30129_2_gram51_run0 := by decide +kernel

private theorem box30129_2_gram51_run : box30129_2_gram49_right.bind (run row30129Orientation.signs 21 0x5241542142b8b29882b598b42194b2849842425142b8b49882b52194b2849842425142b8b2a521a5a285) = box30129_2_gram51_run0 :=
  box30129_2_gram51_run0_eq

def box30129_2_gram51 : Tree 12 := .close 21 0x5241542142b8b29882b598b42194b2849842425142b8b49882b52194b2849842425142b8b2a521a5a285
private theorem box30129_2_gram51_checked : box30129_2_gram51.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram49_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram51_run (by decide +kernel)

def box30129_2_gram49 : Tree 12 := .split 3 0xb48575949154 2 8 (-88882288865599) box30129_2_gram50 box30129_2_gram51
private theorem box30129_2_gram49_checked : box30129_2_gram49.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram45_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram49_run box30129_2_gram49_left_eq box30129_2_gram49_right_eq box30129_2_gram50_checked box30129_2_gram51_checked

def box30129_2_gram45 : Tree 12 := .split 7 0xb2a5a28585baba8585baba8586b5 4 5 (66588335732533) box30129_2_gram46 box30129_2_gram49
private theorem box30129_2_gram45_checked : box30129_2_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram45_run box30129_2_gram45_left_eq box30129_2_gram45_right_eq box30129_2_gram46_checked box30129_2_gram49_checked

private theorem box30129_2_gram52_run : box30129_2_gram44_right.bind (run row30129Orientation.signs 0 0x0) = box30129_2_gram44_right :=
  run_from_zero row30129Orientation.signs 0 box30129_2_gram44_right

private def box30129_2_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram44_right 0 0 4 5 (66588335732533) false).map Grid.toRows)
private def box30129_2_gram52_left : Option (Grid 12) := box30129_2_gram52_leftRows.map Grid.ofRows
private theorem box30129_2_gram52_left_eq : splitChild? row30129Orientation.signs box30129_2_gram44_right 0 0 4 5 (66588335732533) false = box30129_2_gram52_left := by decide +kernel

private def box30129_2_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram44_right 0 0 4 5 (66588335732533) true).map Grid.toRows)
private def box30129_2_gram52_right : Option (Grid 12) := box30129_2_gram52_rightRows.map Grid.ofRows
private theorem box30129_2_gram52_right_eq : splitChild? row30129Orientation.signs box30129_2_gram44_right 0 0 4 5 (66588335732533) true = box30129_2_gram52_right := by decide +kernel

private def box30129_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram52_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754))).map Grid.toRows)
private def box30129_2_gram53_run0 : Option (Grid 12) := box30129_2_gram53_run0Rows.map Grid.ofRows
private theorem box30129_2_gram53_run0_eq : (box30129_2_gram52_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754)) = box30129_2_gram53_run0 := by decide +kernel

private theorem box30129_2_gram53_run : box30129_2_gram52_left.bind (run row30129Orientation.signs 9 0xb874b754875474b954b9b495b4857594b754) = box30129_2_gram53_run0 :=
  box30129_2_gram53_run0_eq

def box30129_2_gram53 : Tree 12 := .close 9 0xb874b754875474b954b9b495b4857594b754
private theorem box30129_2_gram53_checked : box30129_2_gram53.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram52_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram53_run (by decide +kernel)

private def box30129_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram52_right.bind (run row30129Orientation.signs 1 0x9154))).map Grid.toRows)
private def box30129_2_gram54_run0 : Option (Grid 12) := box30129_2_gram54_run0Rows.map Grid.ofRows
private theorem box30129_2_gram54_run0_eq : (box30129_2_gram52_right.bind (run row30129Orientation.signs 1 0x9154)) = box30129_2_gram54_run0 := by decide +kernel

private theorem box30129_2_gram54_run : box30129_2_gram52_right.bind (run row30129Orientation.signs 1 0x9154) = box30129_2_gram54_run0 :=
  box30129_2_gram54_run0_eq

private def box30129_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram54_run0 0 0 2 8 (-88882288865599) false).map Grid.toRows)
private def box30129_2_gram54_left : Option (Grid 12) := box30129_2_gram54_leftRows.map Grid.ofRows
private theorem box30129_2_gram54_left_eq : splitChild? row30129Orientation.signs box30129_2_gram54_run0 0 0 2 8 (-88882288865599) false = box30129_2_gram54_left := by decide +kernel

private def box30129_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram54_run0 0 0 2 8 (-88882288865599) true).map Grid.toRows)
private def box30129_2_gram54_right : Option (Grid 12) := box30129_2_gram54_rightRows.map Grid.ofRows
private theorem box30129_2_gram54_right_eq : splitChild? row30129Orientation.signs box30129_2_gram54_run0 0 0 2 8 (-88882288865599) true = box30129_2_gram54_right := by decide +kernel

private def box30129_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram54_left.bind (run row30129Orientation.signs 10 0x425186b5219442b8b265658286b5b28565828652))).map Grid.toRows)
private def box30129_2_gram55_run0 : Option (Grid 12) := box30129_2_gram55_run0Rows.map Grid.ofRows
private theorem box30129_2_gram55_run0_eq : (box30129_2_gram54_left.bind (run row30129Orientation.signs 10 0x425186b5219442b8b265658286b5b28565828652)) = box30129_2_gram55_run0 := by decide +kernel

private theorem box30129_2_gram55_run : box30129_2_gram54_left.bind (run row30129Orientation.signs 10 0x425186b5219442b8b265658286b5b28565828652) = box30129_2_gram55_run0 :=
  box30129_2_gram55_run0_eq

private def box30129_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram55_run0 0 0 5 8 (-47761049851354) false).map Grid.toRows)
private def box30129_2_gram55_left : Option (Grid 12) := box30129_2_gram55_leftRows.map Grid.ofRows
private theorem box30129_2_gram55_left_eq : splitChild? row30129Orientation.signs box30129_2_gram55_run0 0 0 5 8 (-47761049851354) false = box30129_2_gram55_left := by decide +kernel

private def box30129_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_2_gram55_run0 0 0 5 8 (-47761049851354) true).map Grid.toRows)
private def box30129_2_gram55_right : Option (Grid 12) := box30129_2_gram55_rightRows.map Grid.ofRows
private theorem box30129_2_gram55_right_eq : splitChild? row30129Orientation.signs box30129_2_gram55_run0 0 0 5 8 (-47761049851354) true = box30129_2_gram55_right := by decide +kernel

private def box30129_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram55_left.bind (run row30129Orientation.signs 32 0xb485b482b5625461425164b954b8b28496826582b482615298429642614242b8b498648598429841816581a42194614242b886b56485b26564b521946582a452615264b842b886b5b485b2656582))).map Grid.toRows)
private def box30129_2_gram56_run0 : Option (Grid 12) := box30129_2_gram56_run0Rows.map Grid.ofRows
private theorem box30129_2_gram56_run0_eq : (box30129_2_gram55_left.bind (run row30129Orientation.signs 32 0xb485b482b5625461425164b954b8b28496826582b482615298429642614242b8b498648598429841816581a42194614242b886b56485b26564b521946582a452615264b842b886b5b485b2656582)) = box30129_2_gram56_run0 := by decide +kernel

private def box30129_2_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram56_run0.bind (run row30129Orientation.signs 7 0xb485b482b5625461425164b954b8))).map Grid.toRows)
private def box30129_2_gram56_run32 : Option (Grid 12) := box30129_2_gram56_run32Rows.map Grid.ofRows
private theorem box30129_2_gram56_run32_eq : (box30129_2_gram56_run0.bind (run row30129Orientation.signs 7 0xb485b482b5625461425164b954b8)) = box30129_2_gram56_run32 := by decide +kernel

private theorem box30129_2_gram56_run : box30129_2_gram55_left.bind (run row30129Orientation.signs 39 0xb485b482b5625461425164b954b8b28496826582b482615298429642614242b8b498648598429841816581a42194614242b886b56485b26564b521946582a452615264b842b886b5b485b2656582) = box30129_2_gram56_run32 :=
  run_from_eq row30129Orientation.signs 32 7 0xb485b482b5625461425164b954b8b28496826582b482615298429642614242b8b498648598429841816581a42194614242b886b56485b26564b521946582a452615264b842b886b5b485b2656582 box30129_2_gram56_run0_eq (box30129_2_gram56_run32_eq)

def box30129_2_gram56 : Tree 12 := .close 39 0xb485b482b5625461425164b954b8b28496826582b482615298429642614242b8b498648598429841816581a42194614242b886b56485b26564b521946582a452615264b842b886b5b485b2656582
private theorem box30129_2_gram56_checked : box30129_2_gram56.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram55_left = true :=
  Tree.checkToFrom_close_eq box30129_2_gram56_run (by decide +kernel)

private def box30129_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram55_right.bind (run row30129Orientation.signs 4 0x865265b886b58652))).map Grid.toRows)
private def box30129_2_gram57_run0 : Option (Grid 12) := box30129_2_gram57_run0Rows.map Grid.ofRows
private theorem box30129_2_gram57_run0_eq : (box30129_2_gram55_right.bind (run row30129Orientation.signs 4 0x865265b886b58652)) = box30129_2_gram57_run0 := by decide +kernel

private theorem box30129_2_gram57_run : box30129_2_gram55_right.bind (run row30129Orientation.signs 4 0x865265b886b58652) = box30129_2_gram57_run0 :=
  box30129_2_gram57_run0_eq

def box30129_2_gram57 : Tree 12 := .close 4 0x865265b886b58652
private theorem box30129_2_gram57_checked : box30129_2_gram57.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram57_run (by decide +kernel)

def box30129_2_gram55 : Tree 12 := .split 10 0x425186b5219442b8b265658286b5b28565828652 5 8 (-47761049851354) box30129_2_gram56 box30129_2_gram57
private theorem box30129_2_gram55_checked : box30129_2_gram55.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box30129_2_gram55_run box30129_2_gram55_left_eq box30129_2_gram55_right_eq box30129_2_gram56_checked box30129_2_gram57_checked

private def box30129_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_2_gram54_right.bind (run row30129Orientation.signs 22 0xb9849842425154b842b8b4989842425142b8b26521946582425142b886b5b2652194658242b886b5b2856582))).map Grid.toRows)
private def box30129_2_gram58_run0 : Option (Grid 12) := box30129_2_gram58_run0Rows.map Grid.ofRows
private theorem box30129_2_gram58_run0_eq : (box30129_2_gram54_right.bind (run row30129Orientation.signs 22 0xb9849842425154b842b8b4989842425142b8b26521946582425142b886b5b2652194658242b886b5b2856582)) = box30129_2_gram58_run0 := by decide +kernel

private theorem box30129_2_gram58_run : box30129_2_gram54_right.bind (run row30129Orientation.signs 22 0xb9849842425154b842b8b4989842425142b8b26521946582425142b886b5b2652194658242b886b5b2856582) = box30129_2_gram58_run0 :=
  box30129_2_gram58_run0_eq

def box30129_2_gram58 : Tree 12 := .close 22 0xb9849842425154b842b8b4989842425142b8b26521946582425142b886b5b2652194658242b886b5b2856582
private theorem box30129_2_gram58_checked : box30129_2_gram58.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box30129_2_gram58_run (by decide +kernel)

def box30129_2_gram54 : Tree 12 := .split 1 0x9154 2 8 (-88882288865599) box30129_2_gram55 box30129_2_gram58
private theorem box30129_2_gram54_checked : box30129_2_gram54.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram52_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram54_run box30129_2_gram54_left_eq box30129_2_gram54_right_eq box30129_2_gram55_checked box30129_2_gram58_checked

def box30129_2_gram52 : Tree 12 := .split 0 0x0 4 5 (66588335732533) box30129_2_gram53 box30129_2_gram54
private theorem box30129_2_gram52_checked : box30129_2_gram52.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram44_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram52_run box30129_2_gram52_left_eq box30129_2_gram52_right_eq box30129_2_gram53_checked box30129_2_gram54_checked

def box30129_2_gram44 : Tree 12 := .split 0 0x0 5 8 (-79768569778822) box30129_2_gram45 box30129_2_gram52
theorem box30129_2_gram44_checked : box30129_2_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_2_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_2_gram44_run box30129_2_gram44_left_eq box30129_2_gram44_right_eq box30129_2_gram45_checked box30129_2_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
