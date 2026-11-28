module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box10.Bounds

/-! # Gram checks for row 23791 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box23791_10_gram5_run : box23791_10_gram1_right.bind (run row23791Orientation.signs 0 0x0) = box23791_10_gram1_right :=
  run_from_zero row23791Orientation.signs 0 box23791_10_gram1_right

private def box23791_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram1_right 0 0 1 2 (85376183153041) false).map Grid.toRows)
private def box23791_10_gram5_left : Option (Grid 12) := box23791_10_gram5_leftRows.map Grid.ofRows
private theorem box23791_10_gram5_left_eq : splitChild? row23791Orientation.signs box23791_10_gram1_right 0 0 1 2 (85376183153041) false = box23791_10_gram5_left := by decide +kernel

private def box23791_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram1_right 0 0 1 2 (85376183153041) true).map Grid.toRows)
private def box23791_10_gram5_right : Option (Grid 12) := box23791_10_gram5_rightRows.map Grid.ofRows
private theorem box23791_10_gram5_right_eq : splitChild? row23791Orientation.signs box23791_10_gram1_right 0 0 1 2 (85376183153041) true = box23791_10_gram5_right := by decide +kernel

private def box23791_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram5_left.bind (run row23791Orientation.signs 10 0x6152605281325481502121606052853250213210))).map Grid.toRows)
private def box23791_10_gram6_run0 : Option (Grid 12) := box23791_10_gram6_run0Rows.map Grid.ofRows
private theorem box23791_10_gram6_run0_eq : (box23791_10_gram5_left.bind (run row23791Orientation.signs 10 0x6152605281325481502121606052853250213210)) = box23791_10_gram6_run0 := by decide +kernel

private theorem box23791_10_gram6_run : box23791_10_gram5_left.bind (run row23791Orientation.signs 10 0x6152605281325481502121606052853250213210) = box23791_10_gram6_run0 :=
  box23791_10_gram6_run0_eq

private def box23791_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram6_run0 0 0 0 7 (102146701838104) false).map Grid.toRows)
private def box23791_10_gram6_left : Option (Grid 12) := box23791_10_gram6_leftRows.map Grid.ofRows
private theorem box23791_10_gram6_left_eq : splitChild? row23791Orientation.signs box23791_10_gram6_run0 0 0 0 7 (102146701838104) false = box23791_10_gram6_left := by decide +kernel

private def box23791_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram6_run0 0 0 0 7 (102146701838104) true).map Grid.toRows)
private def box23791_10_gram6_right : Option (Grid 12) := box23791_10_gram6_rightRows.map Grid.ofRows
private theorem box23791_10_gram6_right_eq : splitChild? row23791Orientation.signs box23791_10_gram6_run0 0 0 0 7 (102146701838104) true = box23791_10_gram6_right := by decide +kernel

private def box23791_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram6_left.bind (run row23791Orientation.signs 5 0x81326481826197607620))).map Grid.toRows)
private def box23791_10_gram7_run0 : Option (Grid 12) := box23791_10_gram7_run0Rows.map Grid.ofRows
private theorem box23791_10_gram7_run0_eq : (box23791_10_gram6_left.bind (run row23791Orientation.signs 5 0x81326481826197607620)) = box23791_10_gram7_run0 := by decide +kernel

private theorem box23791_10_gram7_run : box23791_10_gram6_left.bind (run row23791Orientation.signs 5 0x81326481826197607620) = box23791_10_gram7_run0 :=
  box23791_10_gram7_run0_eq

private def box23791_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram7_run0 0 0 1 2 (72228467835444) false).map Grid.toRows)
private def box23791_10_gram7_left : Option (Grid 12) := box23791_10_gram7_leftRows.map Grid.ofRows
private theorem box23791_10_gram7_left_eq : splitChild? row23791Orientation.signs box23791_10_gram7_run0 0 0 1 2 (72228467835444) false = box23791_10_gram7_left := by decide +kernel

private def box23791_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram7_run0 0 0 1 2 (72228467835444) true).map Grid.toRows)
private def box23791_10_gram7_right : Option (Grid 12) := box23791_10_gram7_rightRows.map Grid.ofRows
private theorem box23791_10_gram7_right_eq : splitChild? row23791Orientation.signs box23791_10_gram7_run0 0 0 1 2 (72228467835444) true = box23791_10_gram7_right := by decide +kernel

private def box23791_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram7_left.bind (run row23791Orientation.signs 32 0x91a7a1979186a17671b4b1849863a692b1829762916271628432813284718761826192317460716021607620712064106310a297b2879186928398632153635260528132876182613251532150212160712061204210))).map Grid.toRows)
private def box23791_10_gram8_run0 : Option (Grid 12) := box23791_10_gram8_run0Rows.map Grid.ofRows
private theorem box23791_10_gram8_run0_eq : (box23791_10_gram7_left.bind (run row23791Orientation.signs 32 0x91a7a1979186a17671b4b1849863a692b1829762916271628432813284718761826192317460716021607620712064106310a297b2879186928398632153635260528132876182613251532150212160712061204210)) = box23791_10_gram8_run0 := by decide +kernel

private def box23791_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram8_run0.bind (run row23791Orientation.signs 11 0x91a7a1979186a17671b4b1849863a692b18297629162))).map Grid.toRows)
private def box23791_10_gram8_run32 : Option (Grid 12) := box23791_10_gram8_run32Rows.map Grid.ofRows
private theorem box23791_10_gram8_run32_eq : (box23791_10_gram8_run0.bind (run row23791Orientation.signs 11 0x91a7a1979186a17671b4b1849863a692b18297629162)) = box23791_10_gram8_run32 := by decide +kernel

private theorem box23791_10_gram8_run : box23791_10_gram7_left.bind (run row23791Orientation.signs 43 0x91a7a1979186a17671b4b1849863a692b1829762916271628432813284718761826192317460716021607620712064106310a297b2879186928398632153635260528132876182613251532150212160712061204210) = box23791_10_gram8_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x91a7a1979186a17671b4b1849863a692b1829762916271628432813284718761826192317460716021607620712064106310a297b2879186928398632153635260528132876182613251532150212160712061204210 box23791_10_gram8_run0_eq (box23791_10_gram8_run32_eq)

def box23791_10_gram8 : Tree 12 := .close 43 0x91a7a1979186a17671b4b1849863a692b1829762916271628432813284718761826192317460716021607620712064106310a297b2879186928398632153635260528132876182613251532150212160712061204210
private theorem box23791_10_gram8_checked : box23791_10_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram8_run (by decide +kernel)

private def box23791_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram7_right.bind (run row23791Orientation.signs 32 0xa182a8b7a697a297a8969762923164219162425192319186928373827182916285327532813276818261923191869283738281328261762098636352615260528732813253215021732071203210))).map Grid.toRows)
private def box23791_10_gram9_run0 : Option (Grid 12) := box23791_10_gram9_run0Rows.map Grid.ofRows
private theorem box23791_10_gram9_run0_eq : (box23791_10_gram7_right.bind (run row23791Orientation.signs 32 0xa182a8b7a697a297a8969762923164219162425192319186928373827182916285327532813276818261923191869283738281328261762098636352615260528732813253215021732071203210)) = box23791_10_gram9_run0 := by decide +kernel

private def box23791_10_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram9_run0.bind (run row23791Orientation.signs 7 0xa182a8b7a697a297a89697629231))).map Grid.toRows)
private def box23791_10_gram9_run32 : Option (Grid 12) := box23791_10_gram9_run32Rows.map Grid.ofRows
private theorem box23791_10_gram9_run32_eq : (box23791_10_gram9_run0.bind (run row23791Orientation.signs 7 0xa182a8b7a697a297a89697629231)) = box23791_10_gram9_run32 := by decide +kernel

private theorem box23791_10_gram9_run : box23791_10_gram7_right.bind (run row23791Orientation.signs 39 0xa182a8b7a697a297a8969762923164219162425192319186928373827182916285327532813276818261923191869283738281328261762098636352615260528732813253215021732071203210) = box23791_10_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 7 0xa182a8b7a697a297a8969762923164219162425192319186928373827182916285327532813276818261923191869283738281328261762098636352615260528732813253215021732071203210 box23791_10_gram9_run0_eq (box23791_10_gram9_run32_eq)

private def box23791_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram9_run32 0 0 0 7 (91576211468170) false).map Grid.toRows)
private def box23791_10_gram9_left : Option (Grid 12) := box23791_10_gram9_leftRows.map Grid.ofRows
private theorem box23791_10_gram9_left_eq : splitChild? row23791Orientation.signs box23791_10_gram9_run32 0 0 0 7 (91576211468170) false = box23791_10_gram9_left := by decide +kernel

private def box23791_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram9_run32 0 0 0 7 (91576211468170) true).map Grid.toRows)
private def box23791_10_gram9_right : Option (Grid 12) := box23791_10_gram9_rightRows.map Grid.ofRows
private theorem box23791_10_gram9_right_eq : splitChild? row23791Orientation.signs box23791_10_gram9_run32 0 0 0 7 (91576211468170) true = box23791_10_gram9_right := by decide +kernel

private def box23791_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram9_left.bind (run row23791Orientation.signs 11 0xa296a671762171a991a7a297a1769762768176207120))).map Grid.toRows)
private def box23791_10_gram10_run0 : Option (Grid 12) := box23791_10_gram10_run0Rows.map Grid.ofRows
private theorem box23791_10_gram10_run0_eq : (box23791_10_gram9_left.bind (run row23791Orientation.signs 11 0xa296a671762171a991a7a297a1769762768176207120)) = box23791_10_gram10_run0 := by decide +kernel

private theorem box23791_10_gram10_run : box23791_10_gram9_left.bind (run row23791Orientation.signs 11 0xa296a671762171a991a7a297a1769762768176207120) = box23791_10_gram10_run0 :=
  box23791_10_gram10_run0_eq

def box23791_10_gram10 : Tree 12 := .close 11 0xa296a671762171a991a7a297a1769762768176207120
private theorem box23791_10_gram10_checked : box23791_10_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram10_run (by decide +kernel)

private def box23791_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram9_right.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a076a693a193a391a031903171a991a7a375a193a391a581a54191a7a375a893a193a572a39191a7a297a3759762a5419231547091a7a176a572a697a2979762746076207120))).map Grid.toRows)
private def box23791_10_gram11_run0 : Option (Grid 12) := box23791_10_gram11_run0Rows.map Grid.ofRows
private theorem box23791_10_gram11_run0_eq : (box23791_10_gram9_right.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a076a693a193a391a031903171a991a7a375a193a391a581a54191a7a375a893a193a572a39191a7a297a3759762a5419231547091a7a176a572a697a2979762746076207120)) = box23791_10_gram11_run0 := by decide +kernel

private def box23791_10_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram11_run0.bind (run row23791Orientation.signs 8 0xa6717621a69071a991a7a076a693a193))).map Grid.toRows)
private def box23791_10_gram11_run32 : Option (Grid 12) := box23791_10_gram11_run32Rows.map Grid.ofRows
private theorem box23791_10_gram11_run32_eq : (box23791_10_gram11_run0.bind (run row23791Orientation.signs 8 0xa6717621a69071a991a7a076a693a193)) = box23791_10_gram11_run32 := by decide +kernel

private theorem box23791_10_gram11_run : box23791_10_gram9_right.bind (run row23791Orientation.signs 40 0xa6717621a69071a991a7a076a693a193a391a031903171a991a7a375a193a391a581a54191a7a375a893a193a572a39191a7a297a3759762a5419231547091a7a176a572a697a2979762746076207120) = box23791_10_gram11_run32 :=
  run_from_eq row23791Orientation.signs 32 8 0xa6717621a69071a991a7a076a693a193a391a031903171a991a7a375a193a391a581a54191a7a375a893a193a572a39191a7a297a3759762a5419231547091a7a176a572a697a2979762746076207120 box23791_10_gram11_run0_eq (box23791_10_gram11_run32_eq)

def box23791_10_gram11 : Tree 12 := .close 40 0xa6717621a69071a991a7a076a693a193a391a031903171a991a7a375a193a391a581a54191a7a375a893a193a572a39191a7a297a3759762a5419231547091a7a176a572a697a2979762746076207120
private theorem box23791_10_gram11_checked : box23791_10_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram11_run (by decide +kernel)

def box23791_10_gram9 : Tree 12 := .split 39 0xa182a8b7a697a297a8969762923164219162425192319186928373827182916285327532813276818261923191869283738281328261762098636352615260528732813253215021732071203210 0 7 (91576211468170) box23791_10_gram10 box23791_10_gram11
private theorem box23791_10_gram9_checked : box23791_10_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram9_run box23791_10_gram9_left_eq box23791_10_gram9_right_eq box23791_10_gram10_checked box23791_10_gram11_checked

def box23791_10_gram7 : Tree 12 := .split 5 0x81326481826197607620 1 2 (72228467835444) box23791_10_gram8 box23791_10_gram9
private theorem box23791_10_gram7_checked : box23791_10_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram7_run box23791_10_gram7_left_eq box23791_10_gram7_right_eq box23791_10_gram8_checked box23791_10_gram9_checked

private def box23791_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram6_right.bind (run row23791Orientation.signs 1 0x6481))).map Grid.toRows)
private def box23791_10_gram12_run0 : Option (Grid 12) := box23791_10_gram12_run0Rows.map Grid.ofRows
private theorem box23791_10_gram12_run0_eq : (box23791_10_gram6_right.bind (run row23791Orientation.signs 1 0x6481)) = box23791_10_gram12_run0 := by decide +kernel

private theorem box23791_10_gram12_run : box23791_10_gram6_right.bind (run row23791Orientation.signs 1 0x6481) = box23791_10_gram12_run0 :=
  box23791_10_gram12_run0_eq

private def box23791_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram12_run0 0 0 1 2 (72228467835444) false).map Grid.toRows)
private def box23791_10_gram12_left : Option (Grid 12) := box23791_10_gram12_leftRows.map Grid.ofRows
private theorem box23791_10_gram12_left_eq : splitChild? row23791Orientation.signs box23791_10_gram12_run0 0 0 1 2 (72228467835444) false = box23791_10_gram12_left := by decide +kernel

private def box23791_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram12_run0 0 0 1 2 (72228467835444) true).map Grid.toRows)
private def box23791_10_gram12_right : Option (Grid 12) := box23791_10_gram12_rightRows.map Grid.ofRows
private theorem box23791_10_gram12_right_eq : splitChild? row23791Orientation.signs box23791_10_gram12_run0 0 0 1 2 (72228467835444) true = box23791_10_gram12_right := by decide +kernel

private def box23791_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram12_left.bind (run row23791Orientation.signs 32 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b18490839863976295626052813284718761826180619231802150217460716021607620732064106310918692839863438263526052843281328261325153215021216061204210))).map Grid.toRows)
private def box23791_10_gram13_run0 : Option (Grid 12) := box23791_10_gram13_run0Rows.map Grid.ofRows
private theorem box23791_10_gram13_run0_eq : (box23791_10_gram12_left.bind (run row23791Orientation.signs 32 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b18490839863976295626052813284718761826180619231802150217460716021607620732064106310918692839863438263526052843281328261325153215021216061204210)) = box23791_10_gram13_run0 := by decide +kernel

private def box23791_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram13_run0.bind (run row23791Orientation.signs 32 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b184908398639762))).map Grid.toRows)
private def box23791_10_gram13_run32 : Option (Grid 12) := box23791_10_gram13_run32Rows.map Grid.ofRows
private theorem box23791_10_gram13_run32_eq : (box23791_10_gram13_run0.bind (run row23791Orientation.signs 32 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b184908398639762)) = box23791_10_gram13_run32 := by decide +kernel

private def box23791_10_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram13_run32.bind (run row23791Orientation.signs 6 0x218442b3b273427384b243b2))).map Grid.toRows)
private def box23791_10_gram13_run64 : Option (Grid 12) := box23791_10_gram13_run64Rows.map Grid.ofRows
private theorem box23791_10_gram13_run64_eq : (box23791_10_gram13_run32.bind (run row23791Orientation.signs 6 0x218442b3b273427384b243b2)) = box23791_10_gram13_run64 := by decide +kernel

private theorem box23791_10_gram13_run : box23791_10_gram12_left.bind (run row23791Orientation.signs 70 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b18490839863976295626052813284718761826180619231802150217460716021607620732064106310918692839863438263526052843281328261325153215021216061204210) = box23791_10_gram13_run64 :=
  run_from_eq row23791Orientation.signs 32 38 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b18490839863976295626052813284718761826180619231802150217460716021607620732064106310918692839863438263526052843281328261325153215021216061204210 box23791_10_gram13_run0_eq (run_from_eq row23791Orientation.signs 32 6 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b184908398639762 box23791_10_gram13_run32_eq (box23791_10_gram13_run64_eq))

def box23791_10_gram13 : Tree 12 := .close 70 0x218442b3b273427384b243b2b382b281b271826184217321432171602160762071b4b1644273b1828132b681647143618261426143516490549064106310531094a7b287b18490839863976295626052813284718761826180619231802150217460716021607620732064106310918692839863438263526052843281328261325153215021216061204210
private theorem box23791_10_gram13_checked : box23791_10_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram13_run (by decide +kernel)

private def box23791_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram12_right.bind (run row23791Orientation.signs 19 0x8261928391628532813282619231918681328261813282616410928398636352615253213210))).map Grid.toRows)
private def box23791_10_gram14_run0 : Option (Grid 12) := box23791_10_gram14_run0Rows.map Grid.ofRows
private theorem box23791_10_gram14_run0_eq : (box23791_10_gram12_right.bind (run row23791Orientation.signs 19 0x8261928391628532813282619231918681328261813282616410928398636352615253213210)) = box23791_10_gram14_run0 := by decide +kernel

private theorem box23791_10_gram14_run : box23791_10_gram12_right.bind (run row23791Orientation.signs 19 0x8261928391628532813282619231918681328261813282616410928398636352615253213210) = box23791_10_gram14_run0 :=
  box23791_10_gram14_run0_eq

private def box23791_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram14_run0 0 0 0 7 (112717192208038) false).map Grid.toRows)
private def box23791_10_gram14_left : Option (Grid 12) := box23791_10_gram14_leftRows.map Grid.ofRows
private theorem box23791_10_gram14_left_eq : splitChild? row23791Orientation.signs box23791_10_gram14_run0 0 0 0 7 (112717192208038) false = box23791_10_gram14_left := by decide +kernel

private def box23791_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram14_run0 0 0 0 7 (112717192208038) true).map Grid.toRows)
private def box23791_10_gram14_right : Option (Grid 12) := box23791_10_gram14_rightRows.map Grid.ofRows
private theorem box23791_10_gram14_right_eq : splitChild? row23791Orientation.signs box23791_10_gram14_run0 0 0 0 7 (112717192208038) true = box23791_10_gram14_right := by decide +kernel

private def box23791_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram14_left.bind (run row23791Orientation.signs 7 0x4381428184718721746076207120))).map Grid.toRows)
private def box23791_10_gram15_run0 : Option (Grid 12) := box23791_10_gram15_run0Rows.map Grid.ofRows
private theorem box23791_10_gram15_run0_eq : (box23791_10_gram14_left.bind (run row23791Orientation.signs 7 0x4381428184718721746076207120)) = box23791_10_gram15_run0 := by decide +kernel

private theorem box23791_10_gram15_run : box23791_10_gram14_left.bind (run row23791Orientation.signs 7 0x4381428184718721746076207120) = box23791_10_gram15_run0 :=
  box23791_10_gram15_run0_eq

private def box23791_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram15_run0 0 0 1 2 (78802325494242) false).map Grid.toRows)
private def box23791_10_gram15_left : Option (Grid 12) := box23791_10_gram15_leftRows.map Grid.ofRows
private theorem box23791_10_gram15_left_eq : splitChild? row23791Orientation.signs box23791_10_gram15_run0 0 0 1 2 (78802325494242) false = box23791_10_gram15_left := by decide +kernel

private def box23791_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram15_run0 0 0 1 2 (78802325494242) true).map Grid.toRows)
private def box23791_10_gram15_right : Option (Grid 12) := box23791_10_gram15_rightRows.map Grid.ofRows
private theorem box23791_10_gram15_right_eq : splitChild? row23791Orientation.signs box23791_10_gram15_run0 0 0 1 2 (78802325494242) true = box23791_10_gram15_right := by decide +kernel

private def box23791_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram15_left.bind (run row23791Orientation.signs 32 0xa273a263a372736276a1a391a671a2417321a69071a991a7a697a297a176a0764273a692a072976292319031632143217620a29791869283427398639753745395629162635261526052753281324371a0718261923163215321432150217320712042103210))).map Grid.toRows)
private def box23791_10_gram16_run0 : Option (Grid 12) := box23791_10_gram16_run0Rows.map Grid.ofRows
private theorem box23791_10_gram16_run0_eq : (box23791_10_gram15_left.bind (run row23791Orientation.signs 32 0xa273a263a372736276a1a391a671a2417321a69071a991a7a697a297a176a0764273a692a072976292319031632143217620a29791869283427398639753745395629162635261526052753281324371a0718261923163215321432150217320712042103210)) = box23791_10_gram16_run0 := by decide +kernel

private def box23791_10_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram16_run0.bind (run row23791Orientation.signs 19 0xa273a263a372736276a1a391a671a2417321a69071a991a7a697a297a176a0764273a692a072))).map Grid.toRows)
private def box23791_10_gram16_run32 : Option (Grid 12) := box23791_10_gram16_run32Rows.map Grid.ofRows
private theorem box23791_10_gram16_run32_eq : (box23791_10_gram16_run0.bind (run row23791Orientation.signs 19 0xa273a263a372736276a1a391a671a2417321a69071a991a7a697a297a176a0764273a692a072)) = box23791_10_gram16_run32 := by decide +kernel

private theorem box23791_10_gram16_run : box23791_10_gram15_left.bind (run row23791Orientation.signs 51 0xa273a263a372736276a1a391a671a2417321a69071a991a7a697a297a176a0764273a692a072976292319031632143217620a29791869283427398639753745395629162635261526052753281324371a0718261923163215321432150217320712042103210) = box23791_10_gram16_run32 :=
  run_from_eq row23791Orientation.signs 32 19 0xa273a263a372736276a1a391a671a2417321a69071a991a7a697a297a176a0764273a692a072976292319031632143217620a29791869283427398639753745395629162635261526052753281324371a0718261923163215321432150217320712042103210 box23791_10_gram16_run0_eq (box23791_10_gram16_run32_eq)

def box23791_10_gram16 : Tree 12 := .close 51 0xa273a263a372736276a1a391a671a2417321a69071a991a7a697a297a176a0764273a692a072976292319031632143217620a29791869283427398639753745395629162635261526052753281324371a0718261923163215321432150217320712042103210
private theorem box23791_10_gram16_checked : box23791_10_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram16_run (by decide +kernel)

private def box23791_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram15_right.bind (run row23791Orientation.signs 30 0xa671a69071a991a7a176a076a692a0729762923190317620a2979186928398639753956291626352615260527532a071923153215021732071203210))).map Grid.toRows)
private def box23791_10_gram17_run0 : Option (Grid 12) := box23791_10_gram17_run0Rows.map Grid.ofRows
private theorem box23791_10_gram17_run0_eq : (box23791_10_gram15_right.bind (run row23791Orientation.signs 30 0xa671a69071a991a7a176a076a692a0729762923190317620a2979186928398639753956291626352615260527532a071923153215021732071203210)) = box23791_10_gram17_run0 := by decide +kernel

private theorem box23791_10_gram17_run : box23791_10_gram15_right.bind (run row23791Orientation.signs 30 0xa671a69071a991a7a176a076a692a0729762923190317620a2979186928398639753956291626352615260527532a071923153215021732071203210) = box23791_10_gram17_run0 :=
  box23791_10_gram17_run0_eq

def box23791_10_gram17 : Tree 12 := .close 30 0xa671a69071a991a7a176a076a692a0729762923190317620a2979186928398639753956291626352615260527532a071923153215021732071203210
private theorem box23791_10_gram17_checked : box23791_10_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram17_run (by decide +kernel)

def box23791_10_gram15 : Tree 12 := .split 7 0x4381428184718721746076207120 1 2 (78802325494242) box23791_10_gram16 box23791_10_gram17
private theorem box23791_10_gram15_checked : box23791_10_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram15_run box23791_10_gram15_left_eq box23791_10_gram15_right_eq box23791_10_gram16_checked box23791_10_gram17_checked

private def box23791_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram14_right.bind (run row23791Orientation.signs 32 0x2071703173212170731071b4b184b18284b184717451872171b4b184b273b382b1825481847174518421b273b382b273b382b273b3825481b273b3824251b28787327532847187217460762073207120))).map Grid.toRows)
private def box23791_10_gram18_run0 : Option (Grid 12) := box23791_10_gram18_run0Rows.map Grid.ofRows
private theorem box23791_10_gram18_run0_eq : (box23791_10_gram14_right.bind (run row23791Orientation.signs 32 0x2071703173212170731071b4b184b18284b184717451872171b4b184b273b382b1825481847174518421b273b382b273b382b273b3825481b273b3824251b28787327532847187217460762073207120)) = box23791_10_gram18_run0 := by decide +kernel

private def box23791_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram18_run0.bind (run row23791Orientation.signs 8 0x2071703173212170731071b4b184b182))).map Grid.toRows)
private def box23791_10_gram18_run32 : Option (Grid 12) := box23791_10_gram18_run32Rows.map Grid.ofRows
private theorem box23791_10_gram18_run32_eq : (box23791_10_gram18_run0.bind (run row23791Orientation.signs 8 0x2071703173212170731071b4b184b182)) = box23791_10_gram18_run32 := by decide +kernel

private theorem box23791_10_gram18_run : box23791_10_gram14_right.bind (run row23791Orientation.signs 40 0x2071703173212170731071b4b184b18284b184717451872171b4b184b273b382b1825481847174518421b273b382b273b382b273b3825481b273b3824251b28787327532847187217460762073207120) = box23791_10_gram18_run32 :=
  run_from_eq row23791Orientation.signs 32 8 0x2071703173212170731071b4b184b18284b184717451872171b4b184b273b382b1825481847174518421b273b382b273b382b273b3825481b273b3824251b28787327532847187217460762073207120 box23791_10_gram18_run0_eq (box23791_10_gram18_run32_eq)

def box23791_10_gram18 : Tree 12 := .close 40 0x2071703173212170731071b4b184b18284b184717451872171b4b184b273b382b1825481847174518421b273b382b273b382b273b3825481b273b3824251b28787327532847187217460762073207120
private theorem box23791_10_gram18_checked : box23791_10_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram18_run (by decide +kernel)

def box23791_10_gram14 : Tree 12 := .split 19 0x8261928391628532813282619231918681328261813282616410928398636352615253213210 0 7 (112717192208038) box23791_10_gram15 box23791_10_gram18
private theorem box23791_10_gram14_checked : box23791_10_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram14_run box23791_10_gram14_left_eq box23791_10_gram14_right_eq box23791_10_gram15_checked box23791_10_gram18_checked

def box23791_10_gram12 : Tree 12 := .split 1 0x6481 1 2 (72228467835444) box23791_10_gram13 box23791_10_gram14
private theorem box23791_10_gram12_checked : box23791_10_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram12_run box23791_10_gram12_left_eq box23791_10_gram12_right_eq box23791_10_gram13_checked box23791_10_gram14_checked

def box23791_10_gram6 : Tree 12 := .split 10 0x6152605281325481502121606052853250213210 0 7 (102146701838104) box23791_10_gram7 box23791_10_gram12
private theorem box23791_10_gram6_checked : box23791_10_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram6_run box23791_10_gram6_left_eq box23791_10_gram6_right_eq box23791_10_gram7_checked box23791_10_gram12_checked

private def box23791_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram5_right.bind (run row23791Orientation.signs 32 0x928398637382718263526052843281325481438182618061425153215021213032106152605285328132803254814281826121303210615285328132826150212130321021303210615221303210))).map Grid.toRows)
private def box23791_10_gram19_run0 : Option (Grid 12) := box23791_10_gram19_run0Rows.map Grid.ofRows
private theorem box23791_10_gram19_run0_eq : (box23791_10_gram5_right.bind (run row23791Orientation.signs 32 0x928398637382718263526052843281325481438182618061425153215021213032106152605285328132803254814281826121303210615285328132826150212130321021303210615221303210)) = box23791_10_gram19_run0 := by decide +kernel

private def box23791_10_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram19_run0.bind (run row23791Orientation.signs 7 0x9283986373827182635260528432))).map Grid.toRows)
private def box23791_10_gram19_run32 : Option (Grid 12) := box23791_10_gram19_run32Rows.map Grid.ofRows
private theorem box23791_10_gram19_run32_eq : (box23791_10_gram19_run0.bind (run row23791Orientation.signs 7 0x9283986373827182635260528432)) = box23791_10_gram19_run32 := by decide +kernel

private theorem box23791_10_gram19_run : box23791_10_gram5_right.bind (run row23791Orientation.signs 39 0x928398637382718263526052843281325481438182618061425153215021213032106152605285328132803254814281826121303210615285328132826150212130321021303210615221303210) = box23791_10_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 7 0x928398637382718263526052843281325481438182618061425153215021213032106152605285328132803254814281826121303210615285328132826150212130321021303210615221303210 box23791_10_gram19_run0_eq (box23791_10_gram19_run32_eq)

private def box23791_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram19_run32 0 0 0 7 (102146701838104) false).map Grid.toRows)
private def box23791_10_gram19_left : Option (Grid 12) := box23791_10_gram19_leftRows.map Grid.ofRows
private theorem box23791_10_gram19_left_eq : splitChild? row23791Orientation.signs box23791_10_gram19_run32 0 0 0 7 (102146701838104) false = box23791_10_gram19_left := by decide +kernel

private def box23791_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram19_run32 0 0 0 7 (102146701838104) true).map Grid.toRows)
private def box23791_10_gram19_right : Option (Grid 12) := box23791_10_gram19_rightRows.map Grid.ofRows
private theorem box23791_10_gram19_right_eq : splitChild? row23791Orientation.signs box23791_10_gram19_run32 0 0 0 7 (102146701838104) true = box23791_10_gram19_right := by decide +kernel

private def box23791_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram19_left.bind (run row23791Orientation.signs 6 0x753276817480872073207120))).map Grid.toRows)
private def box23791_10_gram20_run0 : Option (Grid 12) := box23791_10_gram20_run0Rows.map Grid.ofRows
private theorem box23791_10_gram20_run0_eq : (box23791_10_gram19_left.bind (run row23791Orientation.signs 6 0x753276817480872073207120)) = box23791_10_gram20_run0 := by decide +kernel

private theorem box23791_10_gram20_run : box23791_10_gram19_left.bind (run row23791Orientation.signs 6 0x753276817480872073207120) = box23791_10_gram20_run0 :=
  box23791_10_gram20_run0_eq

private def box23791_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram20_run0 0 0 0 7 (91576211468170) false).map Grid.toRows)
private def box23791_10_gram20_left : Option (Grid 12) := box23791_10_gram20_leftRows.map Grid.ofRows
private theorem box23791_10_gram20_left_eq : splitChild? row23791Orientation.signs box23791_10_gram20_run0 0 0 0 7 (91576211468170) false = box23791_10_gram20_left := by decide +kernel

private def box23791_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram20_run0 0 0 0 7 (91576211468170) true).map Grid.toRows)
private def box23791_10_gram20_right : Option (Grid 12) := box23791_10_gram20_rightRows.map Grid.ofRows
private theorem box23791_10_gram20_right_eq : splitChild? row23791Orientation.signs box23791_10_gram20_run0 0 0 0 7 (91576211468170) true = box23791_10_gram20_right := by decide +kernel

private def box23791_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram20_left.bind (run row23791Orientation.signs 32 0x31a991a79186a395a375a17571a474324251a54154709760a597a17642736072a562756250627681437174514051718054709760916087207620a697a297807260727562768143814051847054709760762073207120))).map Grid.toRows)
private def box23791_10_gram21_run0 : Option (Grid 12) := box23791_10_gram21_run0Rows.map Grid.ofRows
private theorem box23791_10_gram21_run0_eq : (box23791_10_gram20_left.bind (run row23791Orientation.signs 32 0x31a991a79186a395a375a17571a474324251a54154709760a597a17642736072a562756250627681437174514051718054709760916087207620a697a297807260727562768143814051847054709760762073207120)) = box23791_10_gram21_run0 := by decide +kernel

private def box23791_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram21_run0.bind (run row23791Orientation.signs 11 0x31a991a79186a395a375a17571a474324251a5415470))).map Grid.toRows)
private def box23791_10_gram21_run32 : Option (Grid 12) := box23791_10_gram21_run32Rows.map Grid.ofRows
private theorem box23791_10_gram21_run32_eq : (box23791_10_gram21_run0.bind (run row23791Orientation.signs 11 0x31a991a79186a395a375a17571a474324251a5415470)) = box23791_10_gram21_run32 := by decide +kernel

private theorem box23791_10_gram21_run : box23791_10_gram20_left.bind (run row23791Orientation.signs 43 0x31a991a79186a395a375a17571a474324251a54154709760a597a17642736072a562756250627681437174514051718054709760916087207620a697a297807260727562768143814051847054709760762073207120) = box23791_10_gram21_run32 :=
  run_from_eq row23791Orientation.signs 32 11 0x31a991a79186a395a375a17571a474324251a54154709760a597a17642736072a562756250627681437174514051718054709760916087207620a697a297807260727562768143814051847054709760762073207120 box23791_10_gram21_run0_eq (box23791_10_gram21_run32_eq)

def box23791_10_gram21 : Tree 12 := .close 43 0x31a991a79186a395a375a17571a474324251a54154709760a597a17642736072a562756250627681437174514051718054709760916087207620a697a297807260727562768143814051847054709760762073207120
private theorem box23791_10_gram21_checked : box23791_10_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram21_run (by decide +kernel)

private def box23791_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram20_right.bind (run row23791Orientation.signs 8 0xa072a6979760a2977681976076207120))).map Grid.toRows)
private def box23791_10_gram22_run0 : Option (Grid 12) := box23791_10_gram22_run0Rows.map Grid.ofRows
private theorem box23791_10_gram22_run0_eq : (box23791_10_gram20_right.bind (run row23791Orientation.signs 8 0xa072a6979760a2977681976076207120)) = box23791_10_gram22_run0 := by decide +kernel

private theorem box23791_10_gram22_run : box23791_10_gram20_right.bind (run row23791Orientation.signs 8 0xa072a6979760a2977681976076207120) = box23791_10_gram22_run0 :=
  box23791_10_gram22_run0_eq

private def box23791_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram22_run0 0 0 1 2 (94768110133963) false).map Grid.toRows)
private def box23791_10_gram22_left : Option (Grid 12) := box23791_10_gram22_leftRows.map Grid.ofRows
private theorem box23791_10_gram22_left_eq : splitChild? row23791Orientation.signs box23791_10_gram22_run0 0 0 1 2 (94768110133963) false = box23791_10_gram22_left := by decide +kernel

private def box23791_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram22_run0 0 0 1 2 (94768110133963) true).map Grid.toRows)
private def box23791_10_gram22_right : Option (Grid 12) := box23791_10_gram22_rightRows.map Grid.ofRows
private theorem box23791_10_gram22_right_eq : splitChild? row23791Orientation.signs box23791_10_gram22_run0 0 0 1 2 (94768110133963) true = box23791_10_gram22_right := by decide +kernel

private def box23791_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram22_left.bind (run row23791Orientation.signs 25 0x217071a991a7a197a176a182718297629162826192317620a8b7a89691869283986363526152605281325321502171203210))).map Grid.toRows)
private def box23791_10_gram23_run0 : Option (Grid 12) := box23791_10_gram23_run0Rows.map Grid.ofRows
private theorem box23791_10_gram23_run0_eq : (box23791_10_gram22_left.bind (run row23791Orientation.signs 25 0x217071a991a7a197a176a182718297629162826192317620a8b7a89691869283986363526152605281325321502171203210)) = box23791_10_gram23_run0 := by decide +kernel

private theorem box23791_10_gram23_run : box23791_10_gram22_left.bind (run row23791Orientation.signs 25 0x217071a991a7a197a176a182718297629162826192317620a8b7a89691869283986363526152605281325321502171203210) = box23791_10_gram23_run0 :=
  box23791_10_gram23_run0_eq

def box23791_10_gram23 : Tree 12 := .close 25 0x217071a991a7a197a176a182718297629162826192317620a8b7a89691869283986363526152605281325321502171203210
private theorem box23791_10_gram23_checked : box23791_10_gram23.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram23_run (by decide +kernel)

private def box23791_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram22_right.bind (run row23791Orientation.signs 27 0xa6717621a69071a991a7a697a197a0979186a176a07690839863975371826352615260527681a0715321802150212130732071203210))).map Grid.toRows)
private def box23791_10_gram24_run0 : Option (Grid 12) := box23791_10_gram24_run0Rows.map Grid.ofRows
private theorem box23791_10_gram24_run0_eq : (box23791_10_gram22_right.bind (run row23791Orientation.signs 27 0xa6717621a69071a991a7a697a197a0979186a176a07690839863975371826352615260527681a0715321802150212130732071203210)) = box23791_10_gram24_run0 := by decide +kernel

private theorem box23791_10_gram24_run : box23791_10_gram22_right.bind (run row23791Orientation.signs 27 0xa6717621a69071a991a7a697a197a0979186a176a07690839863975371826352615260527681a0715321802150212130732071203210) = box23791_10_gram24_run0 :=
  box23791_10_gram24_run0_eq

def box23791_10_gram24 : Tree 12 := .close 27 0xa6717621a69071a991a7a697a197a0979186a176a07690839863975371826352615260527681a0715321802150212130732071203210
private theorem box23791_10_gram24_checked : box23791_10_gram24.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram24_run (by decide +kernel)

def box23791_10_gram22 : Tree 12 := .split 8 0xa072a6979760a2977681976076207120 1 2 (94768110133963) box23791_10_gram23 box23791_10_gram24
private theorem box23791_10_gram22_checked : box23791_10_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram22_run box23791_10_gram22_left_eq box23791_10_gram22_right_eq box23791_10_gram23_checked box23791_10_gram24_checked

def box23791_10_gram20 : Tree 12 := .split 6 0x753276817480872073207120 0 7 (91576211468170) box23791_10_gram21 box23791_10_gram22
private theorem box23791_10_gram20_checked : box23791_10_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram20_run box23791_10_gram20_left_eq box23791_10_gram20_right_eq box23791_10_gram21_checked box23791_10_gram22_checked

private theorem box23791_10_gram25_run : box23791_10_gram19_right.bind (run row23791Orientation.signs 0 0x0) = box23791_10_gram19_right :=
  run_from_zero row23791Orientation.signs 0 box23791_10_gram19_right

private def box23791_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram19_right 0 0 0 7 (112717192208038) false).map Grid.toRows)
private def box23791_10_gram25_left : Option (Grid 12) := box23791_10_gram25_leftRows.map Grid.ofRows
private theorem box23791_10_gram25_left_eq : splitChild? row23791Orientation.signs box23791_10_gram19_right 0 0 0 7 (112717192208038) false = box23791_10_gram25_left := by decide +kernel

private def box23791_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram19_right 0 0 0 7 (112717192208038) true).map Grid.toRows)
private def box23791_10_gram25_right : Option (Grid 12) := box23791_10_gram25_rightRows.map Grid.ofRows
private theorem box23791_10_gram25_right_eq : splitChild? row23791Orientation.signs box23791_10_gram19_right 0 0 0 7 (112717192208038) true = box23791_10_gram25_right := by decide +kernel

private def box23791_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram25_left.bind (run row23791Orientation.signs 6 0x547075327432748087207320))).map Grid.toRows)
private def box23791_10_gram26_run0 : Option (Grid 12) := box23791_10_gram26_run0Rows.map Grid.ofRows
private theorem box23791_10_gram26_run0_eq : (box23791_10_gram25_left.bind (run row23791Orientation.signs 6 0x547075327432748087207320)) = box23791_10_gram26_run0 := by decide +kernel

private theorem box23791_10_gram26_run : box23791_10_gram25_left.bind (run row23791Orientation.signs 6 0x547075327432748087207320) = box23791_10_gram26_run0 :=
  box23791_10_gram26_run0_eq

private def box23791_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram26_run0 0 0 1 2 (94768110133963) false).map Grid.toRows)
private def box23791_10_gram26_left : Option (Grid 12) := box23791_10_gram26_leftRows.map Grid.ofRows
private theorem box23791_10_gram26_left_eq : splitChild? row23791Orientation.signs box23791_10_gram26_run0 0 0 1 2 (94768110133963) false = box23791_10_gram26_left := by decide +kernel

private def box23791_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram26_run0 0 0 1 2 (94768110133963) true).map Grid.toRows)
private def box23791_10_gram26_right : Option (Grid 12) := box23791_10_gram26_rightRows.map Grid.ofRows
private theorem box23791_10_gram26_right_eq : splitChild? row23791Orientation.signs box23791_10_gram26_run0 0 0 1 2 (94768110133963) true = box23791_10_gram26_right := by decide +kernel

private def box23791_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram26_left.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a187a875a07571a4a893a693a593a872a572a3729762a391a0718561a541a2419231903191a7a297a176a076547342739753a692a072956243718761745142519231432154707620a297918692839863975363526152605275328132428184718261745173215321502171203210))).map Grid.toRows)
private def box23791_10_gram27_run0 : Option (Grid 12) := box23791_10_gram27_run0Rows.map Grid.ofRows
private theorem box23791_10_gram27_run0_eq : (box23791_10_gram26_left.bind (run row23791Orientation.signs 32 0xa6717621a69071a991a7a187a875a07571a4a893a693a593a872a572a3729762a391a0718561a541a2419231903191a7a297a176a076547342739753a692a072956243718761745142519231432154707620a297918692839863975363526152605275328132428184718261745173215321502171203210)) = box23791_10_gram27_run0 := by decide +kernel

private def box23791_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram27_run0.bind (run row23791Orientation.signs 28 0xa6717621a69071a991a7a187a875a07571a4a893a693a593a872a572a3729762a391a0718561a541a2419231903191a7a297a176a0765473))).map Grid.toRows)
private def box23791_10_gram27_run32 : Option (Grid 12) := box23791_10_gram27_run32Rows.map Grid.ofRows
private theorem box23791_10_gram27_run32_eq : (box23791_10_gram27_run0.bind (run row23791Orientation.signs 28 0xa6717621a69071a991a7a187a875a07571a4a893a693a593a872a572a3729762a391a0718561a541a2419231903191a7a297a176a0765473)) = box23791_10_gram27_run32 := by decide +kernel

private theorem box23791_10_gram27_run : box23791_10_gram26_left.bind (run row23791Orientation.signs 60 0xa6717621a69071a991a7a187a875a07571a4a893a693a593a872a572a3729762a391a0718561a541a2419231903191a7a297a176a076547342739753a692a072956243718761745142519231432154707620a297918692839863975363526152605275328132428184718261745173215321502171203210) = box23791_10_gram27_run32 :=
  run_from_eq row23791Orientation.signs 32 28 0xa6717621a69071a991a7a187a875a07571a4a893a693a593a872a572a3729762a391a0718561a541a2419231903191a7a297a176a076547342739753a692a072956243718761745142519231432154707620a297918692839863975363526152605275328132428184718261745173215321502171203210 box23791_10_gram27_run0_eq (box23791_10_gram27_run32_eq)

def box23791_10_gram27 : Tree 12 := .close 60 0xa6717621a69071a991a7a187a875a07571a4a893a693a593a872a572a3729762a391a0718561a541a2419231903191a7a297a176a076547342739753a692a072956243718761745142519231432154707620a297918692839863975363526152605275328132428184718261745173215321502171203210
private theorem box23791_10_gram27_checked : box23791_10_gram27.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram27_run (by decide +kernel)

private def box23791_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram26_right.bind (run row23791Orientation.signs 32 0x217071a991a7a187918671a4a893a193986397626352a34274328132437187618261426142519231732153214321649054909160213076207120321094a7a2979586918692839083986397536352615260528532753264814281847174517321532180215021213071203210))).map Grid.toRows)
private def box23791_10_gram28_run0 : Option (Grid 12) := box23791_10_gram28_run0Rows.map Grid.ofRows
private theorem box23791_10_gram28_run0_eq : (box23791_10_gram26_right.bind (run row23791Orientation.signs 32 0x217071a991a7a187918671a4a893a193986397626352a34274328132437187618261426142519231732153214321649054909160213076207120321094a7a2979586918692839083986397536352615260528532753264814281847174517321532180215021213071203210)) = box23791_10_gram28_run0 := by decide +kernel

private def box23791_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram28_run0.bind (run row23791Orientation.signs 22 0x217071a991a7a187918671a4a893a193986397626352a3427432813243718761826142614251923173215321))).map Grid.toRows)
private def box23791_10_gram28_run32 : Option (Grid 12) := box23791_10_gram28_run32Rows.map Grid.ofRows
private theorem box23791_10_gram28_run32_eq : (box23791_10_gram28_run0.bind (run row23791Orientation.signs 22 0x217071a991a7a187918671a4a893a193986397626352a3427432813243718761826142614251923173215321)) = box23791_10_gram28_run32 := by decide +kernel

private theorem box23791_10_gram28_run : box23791_10_gram26_right.bind (run row23791Orientation.signs 54 0x217071a991a7a187918671a4a893a193986397626352a34274328132437187618261426142519231732153214321649054909160213076207120321094a7a2979586918692839083986397536352615260528532753264814281847174517321532180215021213071203210) = box23791_10_gram28_run32 :=
  run_from_eq row23791Orientation.signs 32 22 0x217071a991a7a187918671a4a893a193986397626352a34274328132437187618261426142519231732153214321649054909160213076207120321094a7a2979586918692839083986397536352615260528532753264814281847174517321532180215021213071203210 box23791_10_gram28_run0_eq (box23791_10_gram28_run32_eq)

def box23791_10_gram28 : Tree 12 := .close 54 0x217071a991a7a187918671a4a893a193986397626352a34274328132437187618261426142519231732153214321649054909160213076207120321094a7a2979586918692839083986397536352615260528532753264814281847174517321532180215021213071203210
private theorem box23791_10_gram28_checked : box23791_10_gram28.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram28_run (by decide +kernel)

def box23791_10_gram26 : Tree 12 := .split 6 0x547075327432748087207320 1 2 (94768110133963) box23791_10_gram27 box23791_10_gram28
private theorem box23791_10_gram26_checked : box23791_10_gram26.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box23791_10_gram26_run box23791_10_gram26_left_eq box23791_10_gram26_right_eq box23791_10_gram27_checked box23791_10_gram28_checked

private def box23791_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram25_right.bind (run row23791Orientation.signs 3 0x753274327320))).map Grid.toRows)
private def box23791_10_gram29_run0 : Option (Grid 12) := box23791_10_gram29_run0Rows.map Grid.ofRows
private theorem box23791_10_gram29_run0_eq : (box23791_10_gram25_right.bind (run row23791Orientation.signs 3 0x753274327320)) = box23791_10_gram29_run0 := by decide +kernel

private theorem box23791_10_gram29_run : box23791_10_gram25_right.bind (run row23791Orientation.signs 3 0x753274327320) = box23791_10_gram29_run0 :=
  box23791_10_gram29_run0_eq

private def box23791_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram29_run0 0 0 1 2 (94768110133963) false).map Grid.toRows)
private def box23791_10_gram29_left : Option (Grid 12) := box23791_10_gram29_leftRows.map Grid.ofRows
private theorem box23791_10_gram29_left_eq : splitChild? row23791Orientation.signs box23791_10_gram29_run0 0 0 1 2 (94768110133963) false = box23791_10_gram29_left := by decide +kernel

private def box23791_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_10_gram29_run0 0 0 1 2 (94768110133963) true).map Grid.toRows)
private def box23791_10_gram29_right : Option (Grid 12) := box23791_10_gram29_rightRows.map Grid.ofRows
private theorem box23791_10_gram29_right_eq : splitChild? row23791Orientation.signs box23791_10_gram29_run0 0 0 1 2 (94768110133963) true = box23791_10_gram29_right := by decide +kernel

private def box23791_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram29_left.bind (run row23791Orientation.signs 32 0x21b4b18442b3b2734273b24384b243b2b382b18282614251432142b85473b273b38284328132437142614321649094a79083b2739753b382956282614261806174519231649094a7b2879186928398639753635261526052873275328132648154818471826174518721852173215321502171203210))).map Grid.toRows)
private def box23791_10_gram30_run0 : Option (Grid 12) := box23791_10_gram30_run0Rows.map Grid.ofRows
private theorem box23791_10_gram30_run0_eq : (box23791_10_gram29_left.bind (run row23791Orientation.signs 32 0x21b4b18442b3b2734273b24384b243b2b382b18282614251432142b85473b273b38284328132437142614321649094a79083b2739753b382956282614261806174519231649094a7b2879186928398639753635261526052873275328132648154818471826174518721852173215321502171203210)) = box23791_10_gram30_run0 := by decide +kernel

private def box23791_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram30_run0.bind (run row23791Orientation.signs 27 0x21b4b18442b3b2734273b24384b243b2b382b18282614251432142b85473b273b38284328132437142614321649094a79083b2739753))).map Grid.toRows)
private def box23791_10_gram30_run32 : Option (Grid 12) := box23791_10_gram30_run32Rows.map Grid.ofRows
private theorem box23791_10_gram30_run32_eq : (box23791_10_gram30_run0.bind (run row23791Orientation.signs 27 0x21b4b18442b3b2734273b24384b243b2b382b18282614251432142b85473b273b38284328132437142614321649094a79083b2739753)) = box23791_10_gram30_run32 := by decide +kernel

private theorem box23791_10_gram30_run : box23791_10_gram29_left.bind (run row23791Orientation.signs 59 0x21b4b18442b3b2734273b24384b243b2b382b18282614251432142b85473b273b38284328132437142614321649094a79083b2739753b382956282614261806174519231649094a7b2879186928398639753635261526052873275328132648154818471826174518721852173215321502171203210) = box23791_10_gram30_run32 :=
  run_from_eq row23791Orientation.signs 32 27 0x21b4b18442b3b2734273b24384b243b2b382b18282614251432142b85473b273b38284328132437142614321649094a79083b2739753b382956282614261806174519231649094a7b2879186928398639753635261526052873275328132648154818471826174518721852173215321502171203210 box23791_10_gram30_run0_eq (box23791_10_gram30_run32_eq)

def box23791_10_gram30 : Tree 12 := .close 59 0x21b4b18442b3b2734273b24384b243b2b382b18282614251432142b85473b273b38284328132437142614321649094a79083b2739753b382956282614261806174519231649094a7b2879186928398639753635261526052873275328132648154818471826174518721852173215321502171203210
private theorem box23791_10_gram30_checked : box23791_10_gram30.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box23791_10_gram30_run (by decide +kernel)

private def box23791_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram29_right.bind (run row23791Orientation.signs 32 0xa671a6416421a6907120a176a076a692a0724251923190315490916021307620321094a7a297958691869283908398639753635261526052853275326481a07174517321532180215021213071203210))).map Grid.toRows)
private def box23791_10_gram31_run0 : Option (Grid 12) := box23791_10_gram31_run0Rows.map Grid.ofRows
private theorem box23791_10_gram31_run0_eq : (box23791_10_gram29_right.bind (run row23791Orientation.signs 32 0xa671a6416421a6907120a176a076a692a0724251923190315490916021307620321094a7a297958691869283908398639753635261526052853275326481a07174517321532180215021213071203210)) = box23791_10_gram31_run0 := by decide +kernel

private def box23791_10_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_10_gram31_run0.bind (run row23791Orientation.signs 8 0xa671a6416421a6907120a176a076a692))).map Grid.toRows)
private def box23791_10_gram31_run32 : Option (Grid 12) := box23791_10_gram31_run32Rows.map Grid.ofRows
private theorem box23791_10_gram31_run32_eq : (box23791_10_gram31_run0.bind (run row23791Orientation.signs 8 0xa671a6416421a6907120a176a076a692)) = box23791_10_gram31_run32 := by decide +kernel

private theorem box23791_10_gram31_run : box23791_10_gram29_right.bind (run row23791Orientation.signs 40 0xa671a6416421a6907120a176a076a692a0724251923190315490916021307620321094a7a297958691869283908398639753635261526052853275326481a07174517321532180215021213071203210) = box23791_10_gram31_run32 :=
  run_from_eq row23791Orientation.signs 32 8 0xa671a6416421a6907120a176a076a692a0724251923190315490916021307620321094a7a297958691869283908398639753635261526052853275326481a07174517321532180215021213071203210 box23791_10_gram31_run0_eq (box23791_10_gram31_run32_eq)

def box23791_10_gram31 : Tree 12 := .close 40 0xa671a6416421a6907120a176a076a692a0724251923190315490916021307620321094a7a297958691869283908398639753635261526052853275326481a07174517321532180215021213071203210
private theorem box23791_10_gram31_checked : box23791_10_gram31.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram29_right = true :=
  Tree.checkToFrom_close_eq box23791_10_gram31_run (by decide +kernel)

def box23791_10_gram29 : Tree 12 := .split 3 0x753274327320 1 2 (94768110133963) box23791_10_gram30 box23791_10_gram31
private theorem box23791_10_gram29_checked : box23791_10_gram29.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram25_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram29_run box23791_10_gram29_left_eq box23791_10_gram29_right_eq box23791_10_gram30_checked box23791_10_gram31_checked

def box23791_10_gram25 : Tree 12 := .split 0 0x0 0 7 (112717192208038) box23791_10_gram26 box23791_10_gram29
private theorem box23791_10_gram25_checked : box23791_10_gram25.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram25_run box23791_10_gram25_left_eq box23791_10_gram25_right_eq box23791_10_gram26_checked box23791_10_gram29_checked

def box23791_10_gram19 : Tree 12 := .split 39 0x928398637382718263526052843281325481438182618061425153215021213032106152605285328132803254814281826121303210615285328132826150212130321021303210615221303210 0 7 (102146701838104) box23791_10_gram20 box23791_10_gram25
private theorem box23791_10_gram19_checked : box23791_10_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram19_run box23791_10_gram19_left_eq box23791_10_gram19_right_eq box23791_10_gram20_checked box23791_10_gram25_checked

def box23791_10_gram5 : Tree 12 := .split 0 0x0 1 2 (85376183153041) box23791_10_gram6 box23791_10_gram19
theorem box23791_10_gram5_checked : box23791_10_gram5.checkToFrom row23791Orientation.signs (fun _ => false) box23791_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box23791_10_gram5_run box23791_10_gram5_left_eq box23791_10_gram5_right_eq box23791_10_gram6_checked box23791_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
