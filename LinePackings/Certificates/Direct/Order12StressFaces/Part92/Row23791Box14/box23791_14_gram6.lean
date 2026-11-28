module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23791Box14.Bounds

/-! # Gram checks for row 23791 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23791_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram5_left.bind (run row23791Orientation.signs 7 0x3210605250212160605250216120))).map Grid.toRows)
private def box23791_14_gram6_run0 : Option (Grid 12) := box23791_14_gram6_run0Rows.map Grid.ofRows
private theorem box23791_14_gram6_run0_eq : (box23791_14_gram5_left.bind (run row23791Orientation.signs 7 0x3210605250212160605250216120)) = box23791_14_gram6_run0 := by decide +kernel

private theorem box23791_14_gram6_run : box23791_14_gram5_left.bind (run row23791Orientation.signs 7 0x3210605250212160605250216120) = box23791_14_gram6_run0 :=
  box23791_14_gram6_run0_eq

private def box23791_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram6_run0 0 0 0 7 (106323831010668) false).map Grid.toRows)
private def box23791_14_gram6_left : Option (Grid 12) := box23791_14_gram6_leftRows.map Grid.ofRows
private theorem box23791_14_gram6_left_eq : splitChild? row23791Orientation.signs box23791_14_gram6_run0 0 0 0 7 (106323831010668) false = box23791_14_gram6_left := by decide +kernel

private def box23791_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram6_run0 0 0 0 7 (106323831010668) true).map Grid.toRows)
private def box23791_14_gram6_right : Option (Grid 12) := box23791_14_gram6_rightRows.map Grid.ofRows
private theorem box23791_14_gram6_right_eq : splitChild? row23791Orientation.signs box23791_14_gram6_run0 0 0 0 7 (106323831010668) true = box23791_14_gram6_right := by decide +kernel

private def box23791_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram6_left.bind (run row23791Orientation.signs 4 0x8132826181326481))).map Grid.toRows)
private def box23791_14_gram7_run0 : Option (Grid 12) := box23791_14_gram7_run0Rows.map Grid.ofRows
private theorem box23791_14_gram7_run0_eq : (box23791_14_gram6_left.bind (run row23791Orientation.signs 4 0x8132826181326481)) = box23791_14_gram7_run0 := by decide +kernel

private theorem box23791_14_gram7_run : box23791_14_gram6_left.bind (run row23791Orientation.signs 4 0x8132826181326481) = box23791_14_gram7_run0 :=
  box23791_14_gram7_run0_eq

private def box23791_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram7_run0 0 0 1 2 (75859591347630) false).map Grid.toRows)
private def box23791_14_gram7_left : Option (Grid 12) := box23791_14_gram7_leftRows.map Grid.ofRows
private theorem box23791_14_gram7_left_eq : splitChild? row23791Orientation.signs box23791_14_gram7_run0 0 0 1 2 (75859591347630) false = box23791_14_gram7_left := by decide +kernel

private def box23791_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram7_run0 0 0 1 2 (75859591347630) true).map Grid.toRows)
private def box23791_14_gram7_right : Option (Grid 12) := box23791_14_gram7_rightRows.map Grid.ofRows
private theorem box23791_14_gram7_right_eq : splitChild? row23791Orientation.signs box23791_14_gram7_run0 0 0 1 2 (75859591347630) true = box23791_14_gram7_right := by decide +kernel

private def box23791_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram7_left.bind (run row23791Orientation.signs 32 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863b3827382976291627162605287328261923150217460216076207320712064106310918681939283986391636352605282613251532150219160216061204210))).map Grid.toRows)
private def box23791_14_gram8_run0 : Option (Grid 12) := box23791_14_gram8_run0Rows.map Grid.ofRows
private theorem box23791_14_gram8_run0_eq : (box23791_14_gram7_left.bind (run row23791Orientation.signs 32 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863b3827382976291627162605287328261923150217460216076207320712064106310918681939283986391636352605282613251532150219160216061204210)) = box23791_14_gram8_run0 := by decide +kernel

private def box23791_14_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram8_run0.bind (run row23791Orientation.signs 32 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863))).map Grid.toRows)
private def box23791_14_gram8_run32 : Option (Grid 12) := box23791_14_gram8_run32Rows.map Grid.ofRows
private theorem box23791_14_gram8_run32_eq : (box23791_14_gram8_run0.bind (run row23791Orientation.signs 32 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863)) = box23791_14_gram8_run32 := by decide +kernel

private def box23791_14_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram8_run32.bind (run row23791Orientation.signs 1 0x7321))).map Grid.toRows)
private def box23791_14_gram8_run64 : Option (Grid 12) := box23791_14_gram8_run64Rows.map Grid.ofRows
private theorem box23791_14_gram8_run64_eq : (box23791_14_gram8_run32.bind (run row23791Orientation.signs 1 0x7321)) = box23791_14_gram8_run64 := by decide +kernel

private theorem box23791_14_gram8_run : box23791_14_gram7_left.bind (run row23791Orientation.signs 65 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863b3827382976291627162605287328261923150217460216076207320712064106310918681939283986391636352605282613251532150219160216061204210) = box23791_14_gram8_run64 :=
  run_from_eq row23791Orientation.signs 32 33 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863b3827382976291627162605287328261923150217460216076207320712064106310918681939283986391636352605282613251532150219160216061204210 box23791_14_gram8_run0_eq (run_from_eq row23791Orientation.signs 32 1 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863 box23791_14_gram8_run32_eq (box23791_14_gram8_run64_eq))

def box23791_14_gram8 : Tree 12 := .close 65 0x73212170731071a991a79186a17671a481939863a692a182a872976291627162743243719231432121607620631071a942b7a297b2879186a89381939283b2739863b3827382976291627162605287328261923150217460216076207320712064106310918681939283986391636352605282613251532150219160216061204210
private theorem box23791_14_gram8_checked : box23791_14_gram8.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram8_run (by decide +kernel)

private def box23791_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram7_right.bind (run row23791Orientation.signs 32 0x80619231958692837382718291628532753276814381826192319186928373829162813285618261923164109186928398636352615260528132826153215021732071203210))).map Grid.toRows)
private def box23791_14_gram9_run0 : Option (Grid 12) := box23791_14_gram9_run0Rows.map Grid.ofRows
private theorem box23791_14_gram9_run0_eq : (box23791_14_gram7_right.bind (run row23791Orientation.signs 32 0x80619231958692837382718291628532753276814381826192319186928373829162813285618261923164109186928398636352615260528132826153215021732071203210)) = box23791_14_gram9_run0 := by decide +kernel

private def box23791_14_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram9_run0.bind (run row23791Orientation.signs 3 0x806192319586))).map Grid.toRows)
private def box23791_14_gram9_run32 : Option (Grid 12) := box23791_14_gram9_run32Rows.map Grid.ofRows
private theorem box23791_14_gram9_run32_eq : (box23791_14_gram9_run0.bind (run row23791Orientation.signs 3 0x806192319586)) = box23791_14_gram9_run32 := by decide +kernel

private theorem box23791_14_gram9_run : box23791_14_gram7_right.bind (run row23791Orientation.signs 35 0x80619231958692837382718291628532753276814381826192319186928373829162813285618261923164109186928398636352615260528132826153215021732071203210) = box23791_14_gram9_run32 :=
  run_from_eq row23791Orientation.signs 32 3 0x80619231958692837382718291628532753276814381826192319186928373829162813285618261923164109186928398636352615260528132826153215021732071203210 box23791_14_gram9_run0_eq (box23791_14_gram9_run32_eq)

private def box23791_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram9_run32 0 0 0 7 (96023284392056) false).map Grid.toRows)
private def box23791_14_gram9_left : Option (Grid 12) := box23791_14_gram9_leftRows.map Grid.ofRows
private theorem box23791_14_gram9_left_eq : splitChild? row23791Orientation.signs box23791_14_gram9_run32 0 0 0 7 (96023284392056) false = box23791_14_gram9_left := by decide +kernel

private def box23791_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram9_run32 0 0 0 7 (96023284392056) true).map Grid.toRows)
private def box23791_14_gram9_right : Option (Grid 12) := box23791_14_gram9_rightRows.map Grid.ofRows
private theorem box23791_14_gram9_right_eq : splitChild? row23791Orientation.signs box23791_14_gram9_run32 0 0 0 7 (96023284392056) true = box23791_14_gram9_right := by decide +kernel

private def box23791_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram9_left.bind (run row23791Orientation.signs 32 0xa193a372a391a281a87191a7a287a187a87571a4a893a872a3727432a541a2414321a176427374324251543143218720a697a297427374538072976275627681428143717451435154707460762073207120))).map Grid.toRows)
private def box23791_14_gram10_run0 : Option (Grid 12) := box23791_14_gram10_run0Rows.map Grid.ofRows
private theorem box23791_14_gram10_run0_eq : (box23791_14_gram9_left.bind (run row23791Orientation.signs 32 0xa193a372a391a281a87191a7a287a187a87571a4a893a872a3727432a541a2414321a176427374324251543143218720a697a297427374538072976275627681428143717451435154707460762073207120)) = box23791_14_gram10_run0 := by decide +kernel

private def box23791_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram10_run0.bind (run row23791Orientation.signs 9 0xa193a372a391a281a87191a7a287a187a875))).map Grid.toRows)
private def box23791_14_gram10_run32 : Option (Grid 12) := box23791_14_gram10_run32Rows.map Grid.ofRows
private theorem box23791_14_gram10_run32_eq : (box23791_14_gram10_run0.bind (run row23791Orientation.signs 9 0xa193a372a391a281a87191a7a287a187a875)) = box23791_14_gram10_run32 := by decide +kernel

private theorem box23791_14_gram10_run : box23791_14_gram9_left.bind (run row23791Orientation.signs 41 0xa193a372a391a281a87191a7a287a187a87571a4a893a872a3727432a541a2414321a176427374324251543143218720a697a297427374538072976275627681428143717451435154707460762073207120) = box23791_14_gram10_run32 :=
  run_from_eq row23791Orientation.signs 32 9 0xa193a372a391a281a87191a7a287a187a87571a4a893a872a3727432a541a2414321a176427374324251543143218720a697a297427374538072976275627681428143717451435154707460762073207120 box23791_14_gram10_run0_eq (box23791_14_gram10_run32_eq)

def box23791_14_gram10 : Tree 12 := .close 41 0xa193a372a391a281a87191a7a287a187a87571a4a893a872a3727432a541a2414321a176427374324251543143218720a697a297427374538072976275627681428143717451435154707460762073207120
private theorem box23791_14_gram10_checked : box23791_14_gram10.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram10_run (by decide +kernel)

private def box23791_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram9_right.bind (run row23791Orientation.signs 3 0x548142817620))).map Grid.toRows)
private def box23791_14_gram11_run0 : Option (Grid 12) := box23791_14_gram11_run0Rows.map Grid.ofRows
private theorem box23791_14_gram11_run0_eq : (box23791_14_gram9_right.bind (run row23791Orientation.signs 3 0x548142817620)) = box23791_14_gram11_run0 := by decide +kernel

private theorem box23791_14_gram11_run : box23791_14_gram9_right.bind (run row23791Orientation.signs 3 0x548142817620) = box23791_14_gram11_run0 :=
  box23791_14_gram11_run0_eq

private def box23791_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram11_run0 0 0 1 2 (82234576779759) false).map Grid.toRows)
private def box23791_14_gram11_left : Option (Grid 12) := box23791_14_gram11_leftRows.map Grid.ofRows
private theorem box23791_14_gram11_left_eq : splitChild? row23791Orientation.signs box23791_14_gram11_run0 0 0 1 2 (82234576779759) false = box23791_14_gram11_left := by decide +kernel

private def box23791_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram11_run0 0 0 1 2 (82234576779759) true).map Grid.toRows)
private def box23791_14_gram11_right : Option (Grid 12) := box23791_14_gram11_rightRows.map Grid.ofRows
private theorem box23791_14_gram11_right_eq : splitChild? row23791Orientation.signs box23791_14_gram11_run0 0 0 1 2 (82234576779759) true = box23791_14_gram11_right := by decide +kernel

private def box23791_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram11_left.bind (run row23791Orientation.signs 32 0xa096a076a693a372a391a671a071a24191a7a297a1769283908342739863a6924251543192316321432197607620a29782969186928390834273986374539762916263526152605275328132437192316321532143215021732071203210))).map Grid.toRows)
private def box23791_14_gram12_run0 : Option (Grid 12) := box23791_14_gram12_run0Rows.map Grid.ofRows
private theorem box23791_14_gram12_run0_eq : (box23791_14_gram11_left.bind (run row23791Orientation.signs 32 0xa096a076a693a372a391a671a071a24191a7a297a1769283908342739863a6924251543192316321432197607620a29782969186928390834273986374539762916263526152605275328132437192316321532143215021732071203210)) = box23791_14_gram12_run0 := by decide +kernel

private def box23791_14_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram12_run0.bind (run row23791Orientation.signs 15 0xa096a076a693a372a391a671a071a24191a7a297a1769283908342739863))).map Grid.toRows)
private def box23791_14_gram12_run32 : Option (Grid 12) := box23791_14_gram12_run32Rows.map Grid.ofRows
private theorem box23791_14_gram12_run32_eq : (box23791_14_gram12_run0.bind (run row23791Orientation.signs 15 0xa096a076a693a372a391a671a071a24191a7a297a1769283908342739863)) = box23791_14_gram12_run32 := by decide +kernel

private theorem box23791_14_gram12_run : box23791_14_gram11_left.bind (run row23791Orientation.signs 47 0xa096a076a693a372a391a671a071a24191a7a297a1769283908342739863a6924251543192316321432197607620a29782969186928390834273986374539762916263526152605275328132437192316321532143215021732071203210) = box23791_14_gram12_run32 :=
  run_from_eq row23791Orientation.signs 32 15 0xa096a076a693a372a391a671a071a24191a7a297a1769283908342739863a6924251543192316321432197607620a29782969186928390834273986374539762916263526152605275328132437192316321532143215021732071203210 box23791_14_gram12_run0_eq (box23791_14_gram12_run32_eq)

def box23791_14_gram12 : Tree 12 := .close 47 0xa096a076a693a372a391a671a071a24191a7a297a1769283908342739863a6924251543192316321432197607620a29782969186928390834273986374539762916263526152605275328132437192316321532143215021732071203210
private theorem box23791_14_gram12_checked : box23791_14_gram12.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram12_run (by decide +kernel)

private def box23791_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram11_right.bind (run row23791Orientation.signs 32 0x97a5a5739762a5629562756276a1a3917681a671a54192315421a69071a991a7a697a1979186a176a076908342739863a6927182a0729762916281327681a07182618061425154319231632143217620a2979186928342739863975374537182916263526152605275328132437182614351923153215021732071203210))).map Grid.toRows)
private def box23791_14_gram13_run0 : Option (Grid 12) := box23791_14_gram13_run0Rows.map Grid.ofRows
private theorem box23791_14_gram13_run0_eq : (box23791_14_gram11_right.bind (run row23791Orientation.signs 32 0x97a5a5739762a5629562756276a1a3917681a671a54192315421a69071a991a7a697a1979186a176a076908342739863a6927182a0729762916281327681a07182618061425154319231632143217620a2979186928342739863975374537182916263526152605275328132437182614351923153215021732071203210)) = box23791_14_gram13_run0 := by decide +kernel

private def box23791_14_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram13_run0.bind (run row23791Orientation.signs 31 0x97a5a5739762a5629562756276a1a3917681a671a54192315421a69071a991a7a697a1979186a176a076908342739863a6927182a0729762916281327681))).map Grid.toRows)
private def box23791_14_gram13_run32 : Option (Grid 12) := box23791_14_gram13_run32Rows.map Grid.ofRows
private theorem box23791_14_gram13_run32_eq : (box23791_14_gram13_run0.bind (run row23791Orientation.signs 31 0x97a5a5739762a5629562756276a1a3917681a671a54192315421a69071a991a7a697a1979186a176a076908342739863a6927182a0729762916281327681)) = box23791_14_gram13_run32 := by decide +kernel

private theorem box23791_14_gram13_run : box23791_14_gram11_right.bind (run row23791Orientation.signs 63 0x97a5a5739762a5629562756276a1a3917681a671a54192315421a69071a991a7a697a1979186a176a076908342739863a6927182a0729762916281327681a07182618061425154319231632143217620a2979186928342739863975374537182916263526152605275328132437182614351923153215021732071203210) = box23791_14_gram13_run32 :=
  run_from_eq row23791Orientation.signs 32 31 0x97a5a5739762a5629562756276a1a3917681a671a54192315421a69071a991a7a697a1979186a176a076908342739863a6927182a0729762916281327681a07182618061425154319231632143217620a2979186928342739863975374537182916263526152605275328132437182614351923153215021732071203210 box23791_14_gram13_run0_eq (box23791_14_gram13_run32_eq)

def box23791_14_gram13 : Tree 12 := .close 63 0x97a5a5739762a5629562756276a1a3917681a671a54192315421a69071a991a7a697a1979186a176a076908342739863a6927182a0729762916281327681a07182618061425154319231632143217620a2979186928342739863975374537182916263526152605275328132437182614351923153215021732071203210
private theorem box23791_14_gram13_checked : box23791_14_gram13.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram13_run (by decide +kernel)

def box23791_14_gram11 : Tree 12 := .split 3 0x548142817620 1 2 (82234576779759) box23791_14_gram12 box23791_14_gram13
private theorem box23791_14_gram11_checked : box23791_14_gram11.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram11_run box23791_14_gram11_left_eq box23791_14_gram11_right_eq box23791_14_gram12_checked box23791_14_gram13_checked

def box23791_14_gram9 : Tree 12 := .split 35 0x80619231958692837382718291628532753276814381826192319186928373829162813285618261923164109186928398636352615260528132826153215021732071203210 0 7 (96023284392056) box23791_14_gram10 box23791_14_gram11
private theorem box23791_14_gram9_checked : box23791_14_gram9.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram9_run box23791_14_gram9_left_eq box23791_14_gram9_right_eq box23791_14_gram10_checked box23791_14_gram11_checked

def box23791_14_gram7 : Tree 12 := .split 4 0x8132826181326481 1 2 (75859591347630) box23791_14_gram8 box23791_14_gram9
private theorem box23791_14_gram7_checked : box23791_14_gram7.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram7_run box23791_14_gram7_left_eq box23791_14_gram7_right_eq box23791_14_gram8_checked box23791_14_gram9_checked

private theorem box23791_14_gram14_run : box23791_14_gram6_right.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram6_right :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram6_right

private def box23791_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram6_right 0 0 1 2 (75859591347630) false).map Grid.toRows)
private def box23791_14_gram14_left : Option (Grid 12) := box23791_14_gram14_leftRows.map Grid.ofRows
private theorem box23791_14_gram14_left_eq : splitChild? row23791Orientation.signs box23791_14_gram6_right 0 0 1 2 (75859591347630) false = box23791_14_gram14_left := by decide +kernel

private def box23791_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram6_right 0 0 1 2 (75859591347630) true).map Grid.toRows)
private def box23791_14_gram14_right : Option (Grid 12) := box23791_14_gram14_rightRows.map Grid.ofRows
private theorem box23791_14_gram14_right_eq : splitChild? row23791Orientation.signs box23791_14_gram6_right 0 0 1 2 (75859591347630) true = box23791_14_gram14_right := by decide +kernel

private def box23791_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram14_left.bind (run row23791Orientation.signs 32 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a29791868193928390839863916260528532923150219760746021607620641063108296918692839083986360528132648182618061502121607320631060528132826132515021216061204210))).map Grid.toRows)
private def box23791_14_gram15_run0 : Option (Grid 12) := box23791_14_gram15_run0Rows.map Grid.ofRows
private theorem box23791_14_gram15_run0_eq : (box23791_14_gram14_left.bind (run row23791Orientation.signs 32 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a29791868193928390839863916260528532923150219760746021607620641063108296918692839083986360528132648182618061502121607320631060528132826132515021216061204210)) = box23791_14_gram15_run0 := by decide +kernel

private def box23791_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram15_run0.bind (run row23791Orientation.signs 32 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a297918681939283908398639162))).map Grid.toRows)
private def box23791_14_gram15_run32 : Option (Grid 12) := box23791_14_gram15_run32Rows.map Grid.ofRows
private theorem box23791_14_gram15_run32_eq : (box23791_14_gram15_run0.bind (run row23791Orientation.signs 32 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a297918681939283908398639162)) = box23791_14_gram15_run32 := by decide +kernel

private def box23791_14_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram15_run32.bind (run row23791Orientation.signs 32 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a541543192317321))).map Grid.toRows)
private def box23791_14_gram15_run64 : Option (Grid 12) := box23791_14_gram15_run64Rows.map Grid.ofRows
private theorem box23791_14_gram15_run64_eq : (box23791_14_gram15_run32.bind (run row23791Orientation.signs 32 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a541543192317321)) = box23791_14_gram15_run64 := by decide +kernel

private def box23791_14_gram15_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram15_run64.bind (run row23791Orientation.signs 19 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372))).map Grid.toRows)
private def box23791_14_gram15_run96 : Option (Grid 12) := box23791_14_gram15_run96Rows.map Grid.ofRows
private theorem box23791_14_gram15_run96_eq : (box23791_14_gram15_run64.bind (run row23791Orientation.signs 19 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372)) = box23791_14_gram15_run96 := by decide +kernel

private theorem box23791_14_gram15_run : box23791_14_gram14_left.bind (run row23791Orientation.signs 115 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a29791868193928390839863916260528532923150219760746021607620641063108296918692839083986360528132648182618061502121607320631060528132826132515021216061204210) = box23791_14_gram15_run96 :=
  run_from_eq row23791Orientation.signs 32 83 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a29791868193928390839863916260528532923150219760746021607620641063108296918692839083986360528132648182618061502121607320631060528132826132515021216061204210 box23791_14_gram15_run0_eq (run_from_eq row23791Orientation.signs 32 51 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a297918681939283908398639162 box23791_14_gram15_run32_eq (run_from_eq row23791Orientation.signs 32 19 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a541543192317321 box23791_14_gram15_run64_eq (box23791_14_gram15_run96_eq)))

def box23791_14_gram15 : Tree 12 := .close 115 0x20a7a28770a6a896a296a096a076a693a372a281a671a176a395a875a693a593a582a872a372a541a24154314321a8908720a176a076a8934273a692a391852143218021a297a176a3758193928390834273a692a07291627532a5618061a5415431923173214321976042605310a297829695869186a1768193928390839863a692916264718061923164909760716021607620631094a7a29791868193928390839863916260528532923150219760746021607620641063108296918692839083986360528132648182618061502121607320631060528132826132515021216061204210
private theorem box23791_14_gram15_checked : box23791_14_gram15.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram15_run (by decide +kernel)

private def box23791_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram14_right.bind (run row23791Orientation.signs 12 0x916292319186928398638132826163526152813263213210))).map Grid.toRows)
private def box23791_14_gram16_run0 : Option (Grid 12) := box23791_14_gram16_run0Rows.map Grid.ofRows
private theorem box23791_14_gram16_run0_eq : (box23791_14_gram14_right.bind (run row23791Orientation.signs 12 0x916292319186928398638132826163526152813263213210)) = box23791_14_gram16_run0 := by decide +kernel

private theorem box23791_14_gram16_run : box23791_14_gram14_right.bind (run row23791Orientation.signs 12 0x916292319186928398638132826163526152813263213210) = box23791_14_gram16_run0 :=
  box23791_14_gram16_run0_eq

private def box23791_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram16_run0 0 0 0 7 (116624377629280) false).map Grid.toRows)
private def box23791_14_gram16_left : Option (Grid 12) := box23791_14_gram16_leftRows.map Grid.ofRows
private theorem box23791_14_gram16_left_eq : splitChild? row23791Orientation.signs box23791_14_gram16_run0 0 0 0 7 (116624377629280) false = box23791_14_gram16_left := by decide +kernel

private def box23791_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram16_run0 0 0 0 7 (116624377629280) true).map Grid.toRows)
private def box23791_14_gram16_right : Option (Grid 12) := box23791_14_gram16_rightRows.map Grid.ofRows
private theorem box23791_14_gram16_right_eq : splitChild? row23791Orientation.signs box23791_14_gram16_run0 0 0 0 7 (116624377629280) true = box23791_14_gram16_right := by decide +kernel

private theorem box23791_14_gram17_run : box23791_14_gram16_left.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram16_left :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram16_left

private def box23791_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram16_left 0 0 1 2 (82234576779759) false).map Grid.toRows)
private def box23791_14_gram17_left : Option (Grid 12) := box23791_14_gram17_leftRows.map Grid.ofRows
private theorem box23791_14_gram17_left_eq : splitChild? row23791Orientation.signs box23791_14_gram16_left 0 0 1 2 (82234576779759) false = box23791_14_gram17_left := by decide +kernel

private def box23791_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram16_left 0 0 1 2 (82234576779759) true).map Grid.toRows)
private def box23791_14_gram17_right : Option (Grid 12) := box23791_14_gram17_rightRows.map Grid.ofRows
private theorem box23791_14_gram17_right_eq : splitChild? row23791Orientation.signs box23791_14_gram16_left 0 0 1 2 (82234576779759) true = box23791_14_gram17_right := by decide +kernel

private def box23791_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram17_left.bind (run row23791Orientation.signs 32 0x32a7a287a896a396a296a692a67182619231a2979186a176928398639762916281328261923163217620918698639162635261526052813282619231872163215021732071203210))).map Grid.toRows)
private def box23791_14_gram18_run0 : Option (Grid 12) := box23791_14_gram18_run0Rows.map Grid.ofRows
private theorem box23791_14_gram18_run0_eq : (box23791_14_gram17_left.bind (run row23791Orientation.signs 32 0x32a7a287a896a396a296a692a67182619231a2979186a176928398639762916281328261923163217620918698639162635261526052813282619231872163215021732071203210)) = box23791_14_gram18_run0 := by decide +kernel

private def box23791_14_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram18_run0.bind (run row23791Orientation.signs 4 0x32a7a287a896a396))).map Grid.toRows)
private def box23791_14_gram18_run32 : Option (Grid 12) := box23791_14_gram18_run32Rows.map Grid.ofRows
private theorem box23791_14_gram18_run32_eq : (box23791_14_gram18_run0.bind (run row23791Orientation.signs 4 0x32a7a287a896a396)) = box23791_14_gram18_run32 := by decide +kernel

private theorem box23791_14_gram18_run : box23791_14_gram17_left.bind (run row23791Orientation.signs 36 0x32a7a287a896a396a296a692a67182619231a2979186a176928398639762916281328261923163217620918698639162635261526052813282619231872163215021732071203210) = box23791_14_gram18_run32 :=
  run_from_eq row23791Orientation.signs 32 4 0x32a7a287a896a396a296a692a67182619231a2979186a176928398639762916281328261923163217620918698639162635261526052813282619231872163215021732071203210 box23791_14_gram18_run0_eq (box23791_14_gram18_run32_eq)

def box23791_14_gram18 : Tree 12 := .close 36 0x32a7a287a896a396a296a692a67182619231a2979186a176928398639762916281328261923163217620918698639162635261526052813282619231872163215021732071203210
private theorem box23791_14_gram18_checked : box23791_14_gram18.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram17_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram18_run (by decide +kernel)

private def box23791_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram17_right.bind (run row23791Orientation.signs 32 0xa287a896a296a692a67182619231a2979186a1769283a6929762813282619231a2979186976291628132923176209186928398639162635261526052923187215321502171203210))).map Grid.toRows)
private def box23791_14_gram19_run0 : Option (Grid 12) := box23791_14_gram19_run0Rows.map Grid.ofRows
private theorem box23791_14_gram19_run0_eq : (box23791_14_gram17_right.bind (run row23791Orientation.signs 32 0xa287a896a296a692a67182619231a2979186a1769283a6929762813282619231a2979186976291628132923176209186928398639162635261526052923187215321502171203210)) = box23791_14_gram19_run0 := by decide +kernel

private def box23791_14_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram19_run0.bind (run row23791Orientation.signs 4 0xa287a896a296a692))).map Grid.toRows)
private def box23791_14_gram19_run32 : Option (Grid 12) := box23791_14_gram19_run32Rows.map Grid.ofRows
private theorem box23791_14_gram19_run32_eq : (box23791_14_gram19_run0.bind (run row23791Orientation.signs 4 0xa287a896a296a692)) = box23791_14_gram19_run32 := by decide +kernel

private theorem box23791_14_gram19_run : box23791_14_gram17_right.bind (run row23791Orientation.signs 36 0xa287a896a296a692a67182619231a2979186a1769283a6929762813282619231a2979186976291628132923176209186928398639162635261526052923187215321502171203210) = box23791_14_gram19_run32 :=
  run_from_eq row23791Orientation.signs 32 4 0xa287a896a296a692a67182619231a2979186a1769283a6929762813282619231a2979186976291628132923176209186928398639162635261526052923187215321502171203210 box23791_14_gram19_run0_eq (box23791_14_gram19_run32_eq)

def box23791_14_gram19 : Tree 12 := .close 36 0xa287a896a296a692a67182619231a2979186a1769283a6929762813282619231a2979186976291628132923176209186928398639162635261526052923187215321502171203210
private theorem box23791_14_gram19_checked : box23791_14_gram19.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram17_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram19_run (by decide +kernel)

def box23791_14_gram17 : Tree 12 := .split 0 0x0 1 2 (82234576779759) box23791_14_gram18 box23791_14_gram19
private theorem box23791_14_gram17_checked : box23791_14_gram17.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram16_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram17_run box23791_14_gram17_left_eq box23791_14_gram17_right_eq box23791_14_gram18_checked box23791_14_gram19_checked

private theorem box23791_14_gram20_run : box23791_14_gram16_right.bind (run row23791Orientation.signs 0 0x0) = box23791_14_gram16_right :=
  run_from_zero row23791Orientation.signs 0 box23791_14_gram16_right

private def box23791_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram16_right 0 0 1 2 (82234576779759) false).map Grid.toRows)
private def box23791_14_gram20_left : Option (Grid 12) := box23791_14_gram20_leftRows.map Grid.ofRows
private theorem box23791_14_gram20_left_eq : splitChild? row23791Orientation.signs box23791_14_gram16_right 0 0 1 2 (82234576779759) false = box23791_14_gram20_left := by decide +kernel

private def box23791_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23791Orientation.signs box23791_14_gram16_right 0 0 1 2 (82234576779759) true).map Grid.toRows)
private def box23791_14_gram20_right : Option (Grid 12) := box23791_14_gram20_rightRows.map Grid.ofRows
private theorem box23791_14_gram20_right_eq : splitChild? row23791Orientation.signs box23791_14_gram16_right 0 0 1 2 (82234576779759) true = box23791_14_gram20_right := by decide +kernel

private def box23791_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram20_left.bind (run row23791Orientation.signs 32 0xa673a6927392a672a3729762736276a992a7a396a2969753a671923195869186a17692839863916285328132826192316321762091869283986363526152605275328132826173215321502171203210))).map Grid.toRows)
private def box23791_14_gram21_run0 : Option (Grid 12) := box23791_14_gram21_run0Rows.map Grid.ofRows
private theorem box23791_14_gram21_run0_eq : (box23791_14_gram20_left.bind (run row23791Orientation.signs 32 0xa673a6927392a672a3729762736276a992a7a396a2969753a671923195869186a17692839863916285328132826192316321762091869283986363526152605275328132826173215321502171203210)) = box23791_14_gram21_run0 := by decide +kernel

private def box23791_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram21_run0.bind (run row23791Orientation.signs 8 0xa673a6927392a672a3729762736276a9))).map Grid.toRows)
private def box23791_14_gram21_run32 : Option (Grid 12) := box23791_14_gram21_run32Rows.map Grid.ofRows
private theorem box23791_14_gram21_run32_eq : (box23791_14_gram21_run0.bind (run row23791Orientation.signs 8 0xa673a6927392a672a3729762736276a9)) = box23791_14_gram21_run32 := by decide +kernel

private theorem box23791_14_gram21_run : box23791_14_gram20_left.bind (run row23791Orientation.signs 40 0xa673a6927392a672a3729762736276a992a7a396a2969753a671923195869186a17692839863916285328132826192316321762091869283986363526152605275328132826173215321502171203210) = box23791_14_gram21_run32 :=
  run_from_eq row23791Orientation.signs 32 8 0xa673a6927392a672a3729762736276a992a7a396a2969753a671923195869186a17692839863916285328132826192316321762091869283986363526152605275328132826173215321502171203210 box23791_14_gram21_run0_eq (box23791_14_gram21_run32_eq)

def box23791_14_gram21 : Tree 12 := .close 40 0xa673a6927392a672a3729762736276a992a7a396a2969753a671923195869186a17692839863916285328132826192316321762091869283986363526152605275328132826173215321502171203210
private theorem box23791_14_gram21_checked : box23791_14_gram21.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box23791_14_gram21_run (by decide +kernel)

private def box23791_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23791_14_gram20_right.bind (run row23791Orientation.signs 31 0x912092a7a296a671a176a6929231a29797539162958691869283986385328132826163217620635261526052753281328261732153215021732071203210))).map Grid.toRows)
private def box23791_14_gram22_run0 : Option (Grid 12) := box23791_14_gram22_run0Rows.map Grid.ofRows
private theorem box23791_14_gram22_run0_eq : (box23791_14_gram20_right.bind (run row23791Orientation.signs 31 0x912092a7a296a671a176a6929231a29797539162958691869283986385328132826163217620635261526052753281328261732153215021732071203210)) = box23791_14_gram22_run0 := by decide +kernel

private theorem box23791_14_gram22_run : box23791_14_gram20_right.bind (run row23791Orientation.signs 31 0x912092a7a296a671a176a6929231a29797539162958691869283986385328132826163217620635261526052753281328261732153215021732071203210) = box23791_14_gram22_run0 :=
  box23791_14_gram22_run0_eq

def box23791_14_gram22 : Tree 12 := .close 31 0x912092a7a296a671a176a6929231a29797539162958691869283986385328132826163217620635261526052753281328261732153215021732071203210
private theorem box23791_14_gram22_checked : box23791_14_gram22.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box23791_14_gram22_run (by decide +kernel)

def box23791_14_gram20 : Tree 12 := .split 0 0x0 1 2 (82234576779759) box23791_14_gram21 box23791_14_gram22
private theorem box23791_14_gram20_checked : box23791_14_gram20.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram16_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram20_run box23791_14_gram20_left_eq box23791_14_gram20_right_eq box23791_14_gram21_checked box23791_14_gram22_checked

def box23791_14_gram16 : Tree 12 := .split 12 0x916292319186928398638132826163526152813263213210 0 7 (116624377629280) box23791_14_gram17 box23791_14_gram20
private theorem box23791_14_gram16_checked : box23791_14_gram16.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram14_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram16_run box23791_14_gram16_left_eq box23791_14_gram16_right_eq box23791_14_gram17_checked box23791_14_gram20_checked

def box23791_14_gram14 : Tree 12 := .split 0 0x0 1 2 (75859591347630) box23791_14_gram15 box23791_14_gram16
private theorem box23791_14_gram14_checked : box23791_14_gram14.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram6_right = true :=
  Tree.checkToFrom_split_eq box23791_14_gram14_run box23791_14_gram14_left_eq box23791_14_gram14_right_eq box23791_14_gram15_checked box23791_14_gram16_checked

def box23791_14_gram6 : Tree 12 := .split 7 0x3210605250212160605250216120 0 7 (106323831010668) box23791_14_gram7 box23791_14_gram14
theorem box23791_14_gram6_checked : box23791_14_gram6.checkToFrom row23791Orientation.signs (fun _ => false) box23791_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box23791_14_gram6_run box23791_14_gram6_left_eq box23791_14_gram6_right_eq box23791_14_gram7_checked box23791_14_gram14_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
