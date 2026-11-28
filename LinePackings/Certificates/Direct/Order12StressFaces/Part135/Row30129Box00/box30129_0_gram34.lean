module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box00.Bounds

/-! # Gram checks for row 30129 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_0_gram34_run : box30129_0_gram2_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram2_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram2_right

private def box30129_0_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram2_right 0 0 5 8 (-78516463634980) false).map Grid.toRows)
private def box30129_0_gram34_left : Option (Grid 12) := box30129_0_gram34_leftRows.map Grid.ofRows
private theorem box30129_0_gram34_left_eq : splitChild? row30129Orientation.signs box30129_0_gram2_right 0 0 5 8 (-78516463634980) false = box30129_0_gram34_left := by decide +kernel

private def box30129_0_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram2_right 0 0 5 8 (-78516463634980) true).map Grid.toRows)
private def box30129_0_gram34_right : Option (Grid 12) := box30129_0_gram34_rightRows.map Grid.ofRows
private theorem box30129_0_gram34_right_eq : splitChild? row30129Orientation.signs box30129_0_gram2_right 0 0 5 8 (-78516463634980) true = box30129_0_gram34_right := by decide +kernel

private def box30129_0_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram34_left.bind (run row30129Orientation.signs 8 0xb2a521a5a28585baba8585ba86b5ba85))).map Grid.toRows)
private def box30129_0_gram35_run0 : Option (Grid 12) := box30129_0_gram35_run0Rows.map Grid.ofRows
private theorem box30129_0_gram35_run0_eq : (box30129_0_gram34_left.bind (run row30129Orientation.signs 8 0xb2a521a5a28585baba8585ba86b5ba85)) = box30129_0_gram35_run0 := by decide +kernel

private theorem box30129_0_gram35_run : box30129_0_gram34_left.bind (run row30129Orientation.signs 8 0xb2a521a5a28585baba8585ba86b5ba85) = box30129_0_gram35_run0 :=
  box30129_0_gram35_run0_eq

private def box30129_0_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram35_run0 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box30129_0_gram35_left : Option (Grid 12) := box30129_0_gram35_leftRows.map Grid.ofRows
private theorem box30129_0_gram35_left_eq : splitChild? row30129Orientation.signs box30129_0_gram35_run0 0 0 4 5 (64902393225976) false = box30129_0_gram35_left := by decide +kernel

private def box30129_0_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram35_run0 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box30129_0_gram35_right : Option (Grid 12) := box30129_0_gram35_rightRows.map Grid.ofRows
private theorem box30129_0_gram35_right_eq : splitChild? row30129Orientation.signs box30129_0_gram35_run0 0 0 4 5 (64902393225976) true = box30129_0_gram35_right := by decide +kernel

private def box30129_0_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram35_left.bind (run row30129Orientation.signs 21 0x7594915486b2a2b5b284a4b842b8b284b4989842549142b89854b2549154549142b872a5b49542959154))).map Grid.toRows)
private def box30129_0_gram36_run0 : Option (Grid 12) := box30129_0_gram36_run0Rows.map Grid.ofRows
private theorem box30129_0_gram36_run0_eq : (box30129_0_gram35_left.bind (run row30129Orientation.signs 21 0x7594915486b2a2b5b284a4b842b8b284b4989842549142b89854b2549154549142b872a5b49542959154)) = box30129_0_gram36_run0 := by decide +kernel

private theorem box30129_0_gram36_run : box30129_0_gram35_left.bind (run row30129Orientation.signs 21 0x7594915486b2a2b5b284a4b842b8b284b4989842549142b89854b2549154549142b872a5b49542959154) = box30129_0_gram36_run0 :=
  box30129_0_gram36_run0_eq

private def box30129_0_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram36_run0 0 0 2 8 (-86131158558051) false).map Grid.toRows)
private def box30129_0_gram36_left : Option (Grid 12) := box30129_0_gram36_leftRows.map Grid.ofRows
private theorem box30129_0_gram36_left_eq : splitChild? row30129Orientation.signs box30129_0_gram36_run0 0 0 2 8 (-86131158558051) false = box30129_0_gram36_left := by decide +kernel

private def box30129_0_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram36_run0 0 0 2 8 (-86131158558051) true).map Grid.toRows)
private def box30129_0_gram36_right : Option (Grid 12) := box30129_0_gram36_rightRows.map Grid.ofRows
private theorem box30129_0_gram36_right_eq : splitChild? row30129Orientation.signs box30129_0_gram36_run0 0 0 2 8 (-86131158558051) true = box30129_0_gram36_right := by decide +kernel

private def box30129_0_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram36_left.bind (run row30129Orientation.signs 32 0x6073706360527642654270425042407142a8a4b564b5a2b57195ba8575a472a4b284a2546582a482b562a452854264b842b8a2b5b265b284725486b26582b562))).map Grid.toRows)
private def box30129_0_gram37_run0 : Option (Grid 12) := box30129_0_gram37_run0Rows.map Grid.ofRows
private theorem box30129_0_gram37_run0_eq : (box30129_0_gram36_left.bind (run row30129Orientation.signs 32 0x6073706360527642654270425042407142a8a4b564b5a2b57195ba8575a472a4b284a2546582a482b562a452854264b842b8a2b5b265b284725486b26582b562)) = box30129_0_gram37_run0 := by decide +kernel

private theorem box30129_0_gram37_run : box30129_0_gram36_left.bind (run row30129Orientation.signs 32 0x6073706360527642654270425042407142a8a4b564b5a2b57195ba8575a472a4b284a2546582a482b562a452854264b842b8a2b5b265b284725486b26582b562) = box30129_0_gram37_run0 :=
  box30129_0_gram37_run0_eq

def box30129_0_gram37 : Tree 12 := .close 32 0x6073706360527642654270425042407142a8a4b564b5a2b57195ba8575a472a4b284a2546582a482b562a452854264b842b8a2b5b265b284725486b26582b562
private theorem box30129_0_gram37_checked : box30129_0_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram36_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram37_run (by decide +kernel)

private def box30129_0_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram36_right.bind (run row30129Orientation.signs 9 0x74b5b7a5749575a4ba54b582b482a4825491))).map Grid.toRows)
private def box30129_0_gram38_run0 : Option (Grid 12) := box30129_0_gram38_run0Rows.map Grid.ofRows
private theorem box30129_0_gram38_run0_eq : (box30129_0_gram36_right.bind (run row30129Orientation.signs 9 0x74b5b7a5749575a4ba54b582b482a4825491)) = box30129_0_gram38_run0 := by decide +kernel

private theorem box30129_0_gram38_run : box30129_0_gram36_right.bind (run row30129Orientation.signs 9 0x74b5b7a5749575a4ba54b582b482a4825491) = box30129_0_gram38_run0 :=
  box30129_0_gram38_run0_eq

def box30129_0_gram38 : Tree 12 := .close 9 0x74b5b7a5749575a4ba54b582b482a4825491
private theorem box30129_0_gram38_checked : box30129_0_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram36_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram38_run (by decide +kernel)

def box30129_0_gram36 : Tree 12 := .split 21 0x7594915486b2a2b5b284a4b842b8b284b4989842549142b89854b2549154549142b872a5b49542959154 2 8 (-86131158558051) box30129_0_gram37 box30129_0_gram38
private theorem box30129_0_gram36_checked : box30129_0_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram35_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram36_run box30129_0_gram36_left_eq box30129_0_gram36_right_eq box30129_0_gram37_checked box30129_0_gram38_checked

private def box30129_0_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram35_right.bind (run row30129Orientation.signs 7 0x4251219442b8b485759491544251))).map Grid.toRows)
private def box30129_0_gram39_run0 : Option (Grid 12) := box30129_0_gram39_run0Rows.map Grid.ofRows
private theorem box30129_0_gram39_run0_eq : (box30129_0_gram35_right.bind (run row30129Orientation.signs 7 0x4251219442b8b485759491544251)) = box30129_0_gram39_run0 := by decide +kernel

private theorem box30129_0_gram39_run : box30129_0_gram35_right.bind (run row30129Orientation.signs 7 0x4251219442b8b485759491544251) = box30129_0_gram39_run0 :=
  box30129_0_gram39_run0_eq

private def box30129_0_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram39_run0 0 0 2 8 (-86131158558051) false).map Grid.toRows)
private def box30129_0_gram39_left : Option (Grid 12) := box30129_0_gram39_leftRows.map Grid.ofRows
private theorem box30129_0_gram39_left_eq : splitChild? row30129Orientation.signs box30129_0_gram39_run0 0 0 2 8 (-86131158558051) false = box30129_0_gram39_left := by decide +kernel

private def box30129_0_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram39_run0 0 0 2 8 (-86131158558051) true).map Grid.toRows)
private def box30129_0_gram39_right : Option (Grid 12) := box30129_0_gram39_rightRows.map Grid.ofRows
private theorem box30129_0_gram39_right_eq : splitChild? row30129Orientation.signs box30129_0_gram39_run0 0 0 2 8 (-86131158558051) true = box30129_0_gram39_right := by decide +kernel

private def box30129_0_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram39_left.bind (run row30129Orientation.signs 32 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85b2652194b28486b26582b56298423120321085ba64b842b8ba852194b28486b2b56242b872a5b284a4b8b498a2b5b2949842425142b8b4982194984242b89852))).map Grid.toRows)
private def box30129_0_gram40_run0 : Option (Grid 12) := box30129_0_gram40_run0Rows.map Grid.ofRows
private theorem box30129_0_gram40_run0_eq : (box30129_0_gram39_left.bind (run row30129Orientation.signs 32 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85b2652194b28486b26582b56298423120321085ba64b842b8ba852194b28486b2b56242b872a5b284a4b8b498a2b5b2949842425142b8b4982194984242b89852)) = box30129_0_gram40_run0 := by decide +kernel

private def box30129_0_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram40_run0.bind (run row30129Orientation.signs 32 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85))).map Grid.toRows)
private def box30129_0_gram40_run32 : Option (Grid 12) := box30129_0_gram40_run32Rows.map Grid.ofRows
private theorem box30129_0_gram40_run32_eq : (box30129_0_gram40_run0.bind (run row30129Orientation.signs 32 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85)) = box30129_0_gram40_run32 := by decide +kernel

private def box30129_0_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram40_run32.bind (run row30129Orientation.signs 32 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b15021723031203210))).map Grid.toRows)
private def box30129_0_gram40_run64 : Option (Grid 12) := box30129_0_gram40_run64Rows.map Grid.ofRows
private theorem box30129_0_gram40_run64_eq : (box30129_0_gram40_run32.bind (run row30129Orientation.signs 32 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b15021723031203210)) = box30129_0_gram40_run64 := by decide +kernel

private def box30129_0_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram40_run64.bind (run row30129Orientation.signs 15 0xb65165416450b120612064b560b52194507470636582b562b0624062b052))).map Grid.toRows)
private def box30129_0_gram40_run96 : Option (Grid 12) := box30129_0_gram40_run96Rows.map Grid.ofRows
private theorem box30129_0_gram40_run96_eq : (box30129_0_gram40_run64.bind (run row30129Orientation.signs 15 0xb65165416450b120612064b560b52194507470636582b562b0624062b052)) = box30129_0_gram40_run96 := by decide +kernel

private theorem box30129_0_gram40_run : box30129_0_gram39_left.bind (run row30129Orientation.signs 111 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85b2652194b28486b26582b56298423120321085ba64b842b8ba852194b28486b2b56242b872a5b284a4b8b498a2b5b2949842425142b8b4982194984242b89852) = box30129_0_gram40_run96 :=
  run_from_eq row30129Orientation.signs 32 79 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85b2652194b28486b26582b56298423120321085ba64b842b8ba852194b28486b2b56242b872a5b284a4b8b498a2b5b2949842425142b8b4982194984242b89852 box30129_0_gram40_run0_eq (run_from_eq row30129Orientation.signs 32 47 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85 box30129_0_gram40_run32_eq (run_from_eq row30129Orientation.signs 32 15 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b15021723031203210 box30129_0_gram40_run64_eq (box30129_0_gram40_run96_eq)))

def box30129_0_gram40 : Tree 12 := .close 111 0xb65165416450b120612064b560b52194507470636582b562b0624062b05240527642754250b17230321085ba64b942b864b560b5ba85b26572a4b194b284706386b296826582a482b562b062b05298427642603250b1502172303120321085ba64b942b8b49864b5a2b5ba85a285b26572a4b1942194b284765486b296826582a482b562b062b0529842603250213120321085ba42b8b49864b5a2b5ba85b2652194b28486b26582b56298423120321085ba64b842b8ba852194b28486b2b56242b872a5b284a4b8b498a2b5b2949842425142b8b4982194984242b89852
private theorem box30129_0_gram40_checked : box30129_0_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram40_run (by decide +kernel)

private def box30129_0_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram39_right.bind (run row30129Orientation.signs 14 0xb9849842425142b8b49882b52194b2849842425142b8b2a521a5a285))).map Grid.toRows)
private def box30129_0_gram41_run0 : Option (Grid 12) := box30129_0_gram41_run0Rows.map Grid.ofRows
private theorem box30129_0_gram41_run0_eq : (box30129_0_gram39_right.bind (run row30129Orientation.signs 14 0xb9849842425142b8b49882b52194b2849842425142b8b2a521a5a285)) = box30129_0_gram41_run0 := by decide +kernel

private theorem box30129_0_gram41_run : box30129_0_gram39_right.bind (run row30129Orientation.signs 14 0xb9849842425142b8b49882b52194b2849842425142b8b2a521a5a285) = box30129_0_gram41_run0 :=
  box30129_0_gram41_run0_eq

def box30129_0_gram41 : Tree 12 := .close 14 0xb9849842425142b8b49882b52194b2849842425142b8b2a521a5a285
private theorem box30129_0_gram41_checked : box30129_0_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram39_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram41_run (by decide +kernel)

def box30129_0_gram39 : Tree 12 := .split 7 0x4251219442b8b485759491544251 2 8 (-86131158558051) box30129_0_gram40 box30129_0_gram41
private theorem box30129_0_gram39_checked : box30129_0_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram35_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram39_run box30129_0_gram39_left_eq box30129_0_gram39_right_eq box30129_0_gram40_checked box30129_0_gram41_checked

def box30129_0_gram35 : Tree 12 := .split 8 0xb2a521a5a28585baba8585ba86b5ba85 4 5 (64902393225976) box30129_0_gram36 box30129_0_gram39
private theorem box30129_0_gram35_checked : box30129_0_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram34_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram35_run box30129_0_gram35_left_eq box30129_0_gram35_right_eq box30129_0_gram36_checked box30129_0_gram39_checked

private theorem box30129_0_gram42_run : box30129_0_gram34_right.bind (run row30129Orientation.signs 0 0x0) = box30129_0_gram34_right :=
  run_from_zero row30129Orientation.signs 0 box30129_0_gram34_right

private def box30129_0_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram34_right 0 0 4 5 (64902393225976) false).map Grid.toRows)
private def box30129_0_gram42_left : Option (Grid 12) := box30129_0_gram42_leftRows.map Grid.ofRows
private theorem box30129_0_gram42_left_eq : splitChild? row30129Orientation.signs box30129_0_gram34_right 0 0 4 5 (64902393225976) false = box30129_0_gram42_left := by decide +kernel

private def box30129_0_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram34_right 0 0 4 5 (64902393225976) true).map Grid.toRows)
private def box30129_0_gram42_right : Option (Grid 12) := box30129_0_gram42_rightRows.map Grid.ofRows
private theorem box30129_0_gram42_right_eq : splitChild? row30129Orientation.signs box30129_0_gram34_right 0 0 4 5 (64902393225976) true = box30129_0_gram42_right := by decide +kernel

private def box30129_0_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram42_left.bind (run row30129Orientation.signs 7 0xb874b754875454b9b495b4857594))).map Grid.toRows)
private def box30129_0_gram43_run0 : Option (Grid 12) := box30129_0_gram43_run0Rows.map Grid.ofRows
private theorem box30129_0_gram43_run0_eq : (box30129_0_gram42_left.bind (run row30129Orientation.signs 7 0xb874b754875454b9b495b4857594)) = box30129_0_gram43_run0 := by decide +kernel

private theorem box30129_0_gram43_run : box30129_0_gram42_left.bind (run row30129Orientation.signs 7 0xb874b754875454b9b495b4857594) = box30129_0_gram43_run0 :=
  box30129_0_gram43_run0_eq

def box30129_0_gram43 : Tree 12 := .close 7 0xb874b754875454b9b495b4857594
private theorem box30129_0_gram43_checked : box30129_0_gram43.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram42_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram43_run (by decide +kernel)

private def box30129_0_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram42_right.bind (run row30129Orientation.signs 2 0xb4959154))).map Grid.toRows)
private def box30129_0_gram44_run0 : Option (Grid 12) := box30129_0_gram44_run0Rows.map Grid.ofRows
private theorem box30129_0_gram44_run0_eq : (box30129_0_gram42_right.bind (run row30129Orientation.signs 2 0xb4959154)) = box30129_0_gram44_run0 := by decide +kernel

private theorem box30129_0_gram44_run : box30129_0_gram42_right.bind (run row30129Orientation.signs 2 0xb4959154) = box30129_0_gram44_run0 :=
  box30129_0_gram44_run0_eq

private def box30129_0_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram44_run0 0 0 2 8 (-86131158558051) false).map Grid.toRows)
private def box30129_0_gram44_left : Option (Grid 12) := box30129_0_gram44_leftRows.map Grid.ofRows
private theorem box30129_0_gram44_left_eq : splitChild? row30129Orientation.signs box30129_0_gram44_run0 0 0 2 8 (-86131158558051) false = box30129_0_gram44_left := by decide +kernel

private def box30129_0_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram44_run0 0 0 2 8 (-86131158558051) true).map Grid.toRows)
private def box30129_0_gram44_right : Option (Grid 12) := box30129_0_gram44_rightRows.map Grid.ofRows
private theorem box30129_0_gram44_right_eq : splitChild? row30129Orientation.signs box30129_0_gram44_run0 0 0 2 8 (-86131158558051) true = box30129_0_gram44_right := by decide +kernel

private def box30129_0_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram44_left.bind (run row30129Orientation.signs 21 0x42b8b2656582854242b886b5b26565828542425142b886b5b2652194658242b886b5b285b26565828652))).map Grid.toRows)
private def box30129_0_gram45_run0 : Option (Grid 12) := box30129_0_gram45_run0Rows.map Grid.ofRows
private theorem box30129_0_gram45_run0_eq : (box30129_0_gram44_left.bind (run row30129Orientation.signs 21 0x42b8b2656582854242b886b5b26565828542425142b886b5b2652194658242b886b5b285b26565828652)) = box30129_0_gram45_run0 := by decide +kernel

private theorem box30129_0_gram45_run : box30129_0_gram44_left.bind (run row30129Orientation.signs 21 0x42b8b2656582854242b886b5b26565828542425142b886b5b2652194658242b886b5b285b26565828652) = box30129_0_gram45_run0 :=
  box30129_0_gram45_run0_eq

private def box30129_0_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram45_run0 0 0 5 8 (-48351787433063) false).map Grid.toRows)
private def box30129_0_gram45_left : Option (Grid 12) := box30129_0_gram45_leftRows.map Grid.ofRows
private theorem box30129_0_gram45_left_eq : splitChild? row30129Orientation.signs box30129_0_gram45_run0 0 0 5 8 (-48351787433063) false = box30129_0_gram45_left := by decide +kernel

private def box30129_0_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_0_gram45_run0 0 0 5 8 (-48351787433063) true).map Grid.toRows)
private def box30129_0_gram45_right : Option (Grid 12) := box30129_0_gram45_rightRows.map Grid.ofRows
private theorem box30129_0_gram45_right_eq : splitChild? row30129Orientation.signs box30129_0_gram45_run0 0 0 5 8 (-48351787433063) true = box30129_0_gram45_right := by decide +kernel

private def box30129_0_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram45_left.bind (run row30129Orientation.signs 14 0x5241542154b842b8b49821949842984142b8b485b285b26565828152))).map Grid.toRows)
private def box30129_0_gram46_run0 : Option (Grid 12) := box30129_0_gram46_run0Rows.map Grid.ofRows
private theorem box30129_0_gram46_run0_eq : (box30129_0_gram45_left.bind (run row30129Orientation.signs 14 0x5241542154b842b8b49821949842984142b8b485b285b26565828152)) = box30129_0_gram46_run0 := by decide +kernel

private theorem box30129_0_gram46_run : box30129_0_gram45_left.bind (run row30129Orientation.signs 14 0x5241542154b842b8b49821949842984142b8b485b285b26565828152) = box30129_0_gram46_run0 :=
  box30129_0_gram46_run0_eq

def box30129_0_gram46 : Tree 12 := .close 14 0x5241542154b842b8b49821949842984142b8b485b285b26565828152
private theorem box30129_0_gram46_checked : box30129_0_gram46.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram45_left = true :=
  Tree.checkToFrom_close_eq box30129_0_gram46_run (by decide +kernel)

private def box30129_0_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram45_right.bind (run row30129Orientation.signs 3 0x854242858542))).map Grid.toRows)
private def box30129_0_gram47_run0 : Option (Grid 12) := box30129_0_gram47_run0Rows.map Grid.ofRows
private theorem box30129_0_gram47_run0_eq : (box30129_0_gram45_right.bind (run row30129Orientation.signs 3 0x854242858542)) = box30129_0_gram47_run0 := by decide +kernel

private theorem box30129_0_gram47_run : box30129_0_gram45_right.bind (run row30129Orientation.signs 3 0x854242858542) = box30129_0_gram47_run0 :=
  box30129_0_gram47_run0_eq

def box30129_0_gram47 : Tree 12 := .close 3 0x854242858542
private theorem box30129_0_gram47_checked : box30129_0_gram47.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram45_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram47_run (by decide +kernel)

def box30129_0_gram45 : Tree 12 := .split 21 0x42b8b2656582854242b886b5b26565828542425142b886b5b2652194658242b886b5b285b26565828652 5 8 (-48351787433063) box30129_0_gram46 box30129_0_gram47
private theorem box30129_0_gram45_checked : box30129_0_gram45.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram44_left = true :=
  Tree.checkToFrom_split_eq box30129_0_gram45_run box30129_0_gram45_left_eq box30129_0_gram45_right_eq box30129_0_gram46_checked box30129_0_gram47_checked

private def box30129_0_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_0_gram44_right.bind (run row30129Orientation.signs 21 0xb842425154b842b8b498b26565829842425142b886b5b2652194658242b886b5b265658286b5b2856582))).map Grid.toRows)
private def box30129_0_gram48_run0 : Option (Grid 12) := box30129_0_gram48_run0Rows.map Grid.ofRows
private theorem box30129_0_gram48_run0_eq : (box30129_0_gram44_right.bind (run row30129Orientation.signs 21 0xb842425154b842b8b498b26565829842425142b886b5b2652194658242b886b5b265658286b5b2856582)) = box30129_0_gram48_run0 := by decide +kernel

private theorem box30129_0_gram48_run : box30129_0_gram44_right.bind (run row30129Orientation.signs 21 0xb842425154b842b8b498b26565829842425142b886b5b2652194658242b886b5b265658286b5b2856582) = box30129_0_gram48_run0 :=
  box30129_0_gram48_run0_eq

def box30129_0_gram48 : Tree 12 := .close 21 0xb842425154b842b8b498b26565829842425142b886b5b2652194658242b886b5b265658286b5b2856582
private theorem box30129_0_gram48_checked : box30129_0_gram48.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram44_right = true :=
  Tree.checkToFrom_close_eq box30129_0_gram48_run (by decide +kernel)

def box30129_0_gram44 : Tree 12 := .split 2 0xb4959154 2 8 (-86131158558051) box30129_0_gram45 box30129_0_gram48
private theorem box30129_0_gram44_checked : box30129_0_gram44.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram42_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram44_run box30129_0_gram44_left_eq box30129_0_gram44_right_eq box30129_0_gram45_checked box30129_0_gram48_checked

def box30129_0_gram42 : Tree 12 := .split 0 0x0 4 5 (64902393225976) box30129_0_gram43 box30129_0_gram44
private theorem box30129_0_gram42_checked : box30129_0_gram42.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram34_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram42_run box30129_0_gram42_left_eq box30129_0_gram42_right_eq box30129_0_gram43_checked box30129_0_gram44_checked

def box30129_0_gram34 : Tree 12 := .split 0 0x0 5 8 (-78516463634980) box30129_0_gram35 box30129_0_gram42
theorem box30129_0_gram34_checked : box30129_0_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30129_0_gram34_run box30129_0_gram34_left_eq box30129_0_gram34_right_eq box30129_0_gram35_checked box30129_0_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
