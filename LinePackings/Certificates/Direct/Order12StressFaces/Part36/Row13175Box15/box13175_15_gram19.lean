module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part36.Row13175Box15.Bounds

/-! # Gram checks for row 13175 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box13175_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram3_right.bind (run row13175Orientation.signs 2 0x32704031))).map Grid.toRows)
private def box13175_15_gram19_run0 : Option (Grid 12) := box13175_15_gram19_run0Rows.map Grid.ofRows
private theorem box13175_15_gram19_run0_eq : (box13175_15_gram3_right.bind (run row13175Orientation.signs 2 0x32704031)) = box13175_15_gram19_run0 := by decide +kernel

private theorem box13175_15_gram19_run : box13175_15_gram3_right.bind (run row13175Orientation.signs 2 0x32704031) = box13175_15_gram19_run0 :=
  box13175_15_gram19_run0_eq

private def box13175_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram19_run0 0 0 4 7 (-84154388221791) false).map Grid.toRows)
private def box13175_15_gram19_left : Option (Grid 12) := box13175_15_gram19_leftRows.map Grid.ofRows
private theorem box13175_15_gram19_left_eq : splitChild? row13175Orientation.signs box13175_15_gram19_run0 0 0 4 7 (-84154388221791) false = box13175_15_gram19_left := by decide +kernel

private def box13175_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram19_run0 0 0 4 7 (-84154388221791) true).map Grid.toRows)
private def box13175_15_gram19_right : Option (Grid 12) := box13175_15_gram19_rightRows.map Grid.ofRows
private theorem box13175_15_gram19_right_eq : splitChild? row13175Orientation.signs box13175_15_gram19_run0 0 0 4 7 (-84154388221791) true = box13175_15_gram19_right := by decide +kernel

private def box13175_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram19_left.bind (run row13175Orientation.signs 12 0x42102130324042102130324042102130b05454b7ba744273))).map Grid.toRows)
private def box13175_15_gram20_run0 : Option (Grid 12) := box13175_15_gram20_run0Rows.map Grid.ofRows
private theorem box13175_15_gram20_run0_eq : (box13175_15_gram19_left.bind (run row13175Orientation.signs 12 0x42102130324042102130324042102130b05454b7ba744273)) = box13175_15_gram20_run0 := by decide +kernel

private theorem box13175_15_gram20_run : box13175_15_gram19_left.bind (run row13175Orientation.signs 12 0x42102130324042102130324042102130b05454b7ba744273) = box13175_15_gram20_run0 :=
  box13175_15_gram20_run0_eq

private def box13175_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram20_run0 0 0 3 4 (88633859279817) false).map Grid.toRows)
private def box13175_15_gram20_left : Option (Grid 12) := box13175_15_gram20_leftRows.map Grid.ofRows
private theorem box13175_15_gram20_left_eq : splitChild? row13175Orientation.signs box13175_15_gram20_run0 0 0 3 4 (88633859279817) false = box13175_15_gram20_left := by decide +kernel

private def box13175_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram20_run0 0 0 3 4 (88633859279817) true).map Grid.toRows)
private def box13175_15_gram20_right : Option (Grid 12) := box13175_15_gram20_rightRows.map Grid.ofRows
private theorem box13175_15_gram20_right_eq : splitChild? row13175Orientation.signs box13175_15_gram20_run0 0 0 3 4 (88633859279817) true = box13175_15_gram20_right := by decide +kernel

private def box13175_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram20_left.bind (run row13175Orientation.signs 32 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231a940324021309043423132402130421093b8934032402130421090b8a0b4b043904140313240))).map Grid.toRows)
private def box13175_15_gram21_run0 : Option (Grid 12) := box13175_15_gram21_run0Rows.map Grid.ofRows
private theorem box13175_15_gram21_run0_eq : (box13175_15_gram20_left.bind (run row13175Orientation.signs 32 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231a940324021309043423132402130421093b8934032402130421090b8a0b4b043904140313240)) = box13175_15_gram21_run0 := by decide +kernel

private def box13175_15_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram21_run0.bind (run row13175Orientation.signs 32 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a2969243423132402130))).map Grid.toRows)
private def box13175_15_gram21_run32 : Option (Grid 12) := box13175_15_gram21_run32Rows.map Grid.ofRows
private theorem box13175_15_gram21_run32_eq : (box13175_15_gram21_run0.bind (run row13175Orientation.signs 32 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a2969243423132402130)) = box13175_15_gram21_run32 := by decide +kernel

private def box13175_15_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram21_run32.bind (run row13175Orientation.signs 18 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a296))).map Grid.toRows)
private def box13175_15_gram21_run64 : Option (Grid 12) := box13175_15_gram21_run64Rows.map Grid.ofRows
private theorem box13175_15_gram21_run64_eq : (box13175_15_gram21_run32.bind (run row13175Orientation.signs 18 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a296)) = box13175_15_gram21_run64 := by decide +kernel

private theorem box13175_15_gram21_run : box13175_15_gram20_left.bind (run row13175Orientation.signs 82 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231a940324021309043423132402130421093b8934032402130421090b8a0b4b043904140313240) = box13175_15_gram21_run64 :=
  run_from_eq row13175Orientation.signs 32 50 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231a940324021309043423132402130421093b8934032402130421090b8a0b4b043904140313240 box13175_15_gram21_run0_eq (run_from_eq row13175Orientation.signs 32 18 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a2969243423132402130 box13175_15_gram21_run32_eq (box13175_15_gram21_run64_eq))

def box13175_15_gram21 : Tree 12 := .close 82 0x8054849380938453904354a2906293425342504260324231403132402130432092a6a29642a5a25492434231a9403240213042a792a6a2966394a254a05492435042423132402130642042a7a296924360a242313240213042a7a296924342313240213042a7a296924342313240213042a7a29692434231324021304231a940324021309043423132402130421093b8934032402130421090b8a0b4b043904140313240
private theorem box13175_15_gram21_checked : box13175_15_gram21.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box13175_15_gram21_run (by decide +kernel)

private def box13175_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram20_right.bind (run row13175Orientation.signs 32 0x9142913242313240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b043704390414031))).map Grid.toRows)
private def box13175_15_gram22_run0 : Option (Grid 12) := box13175_15_gram22_run0Rows.map Grid.ofRows
private theorem box13175_15_gram22_run0_eq : (box13175_15_gram20_right.bind (run row13175Orientation.signs 32 0x9142913242313240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b043704390414031)) = box13175_15_gram22_run0 := by decide +kernel

private def box13175_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram22_run0.bind (run row13175Orientation.signs 5 0x91429132423132402130))).map Grid.toRows)
private def box13175_15_gram22_run32 : Option (Grid 12) := box13175_15_gram22_run32Rows.map Grid.ofRows
private theorem box13175_15_gram22_run32_eq : (box13175_15_gram22_run0.bind (run row13175Orientation.signs 5 0x91429132423132402130)) = box13175_15_gram22_run32 := by decide +kernel

private theorem box13175_15_gram22_run : box13175_15_gram20_right.bind (run row13175Orientation.signs 37 0x9142913242313240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b043704390414031) = box13175_15_gram22_run32 :=
  run_from_eq row13175Orientation.signs 32 5 0x9142913242313240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b043704390414031 box13175_15_gram22_run0_eq (box13175_15_gram22_run32_eq)

def box13175_15_gram22 : Tree 12 := .close 37 0x9142913242313240213032104297219792a697a4a25497439243914374324231a94032407130213093b8a0b4b07470324231934032407230421090b8b07470544273b043704390414031
private theorem box13175_15_gram22_checked : box13175_15_gram22.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box13175_15_gram22_run (by decide +kernel)

def box13175_15_gram20 : Tree 12 := .split 12 0x42102130324042102130324042102130b05454b7ba744273 3 4 (88633859279817) box13175_15_gram21 box13175_15_gram22
private theorem box13175_15_gram20_checked : box13175_15_gram20.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box13175_15_gram20_run box13175_15_gram20_left_eq box13175_15_gram20_right_eq box13175_15_gram21_checked box13175_15_gram22_checked

private def box13175_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram19_right.bind (run row13175Orientation.signs 11 0x74a5a5b7b1a7ba7474a5b0545140a5b754a797b4ba74))).map Grid.toRows)
private def box13175_15_gram23_run0 : Option (Grid 12) := box13175_15_gram23_run0Rows.map Grid.ofRows
private theorem box13175_15_gram23_run0_eq : (box13175_15_gram19_right.bind (run row13175Orientation.signs 11 0x74a5a5b7b1a7ba7474a5b0545140a5b754a797b4ba74)) = box13175_15_gram23_run0 := by decide +kernel

private theorem box13175_15_gram23_run : box13175_15_gram19_right.bind (run row13175Orientation.signs 11 0x74a5a5b7b1a7ba7474a5b0545140a5b754a797b4ba74) = box13175_15_gram23_run0 :=
  box13175_15_gram23_run0_eq

private def box13175_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram23_run0 0 0 3 4 (88633859279817) false).map Grid.toRows)
private def box13175_15_gram23_left : Option (Grid 12) := box13175_15_gram23_leftRows.map Grid.ofRows
private theorem box13175_15_gram23_left_eq : splitChild? row13175Orientation.signs box13175_15_gram23_run0 0 0 3 4 (88633859279817) false = box13175_15_gram23_left := by decide +kernel

private def box13175_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram23_run0 0 0 3 4 (88633859279817) true).map Grid.toRows)
private def box13175_15_gram23_right : Option (Grid 12) := box13175_15_gram23_rightRows.map Grid.ofRows
private theorem box13175_15_gram23_right_eq : splitChild? row13175Orientation.signs box13175_15_gram23_run0 0 0 3 4 (88633859279817) true = box13175_15_gram23_right := by decide +kernel

private def box13175_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram23_left.bind (run row13175Orientation.signs 32 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296b875a394a3549271a94021308753974391439043324093b853b890b8b3a7b875a354a05442b387534210a0b4b3745374b07450747143b0437043904140312130))).map Grid.toRows)
private def box13175_15_gram24_run0 : Option (Grid 12) := box13175_15_gram24_run0Rows.map Grid.ofRows
private theorem box13175_15_gram24_run0_eq : (box13175_15_gram23_left.bind (run row13175Orientation.signs 32 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296b875a394a3549271a94021308753974391439043324093b853b890b8b3a7b875a354a05442b387534210a0b4b3745374b07450747143b0437043904140312130)) = box13175_15_gram24_run0 := by decide +kernel

private def box13175_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram24_run0.bind (run row13175Orientation.signs 32 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296))).map Grid.toRows)
private def box13175_15_gram24_run32 : Option (Grid 12) := box13175_15_gram24_run32Rows.map Grid.ofRows
private theorem box13175_15_gram24_run32_eq : (box13175_15_gram24_run0.bind (run row13175Orientation.signs 32 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296)) = box13175_15_gram24_run32 := by decide +kernel

private def box13175_15_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram24_run32.bind (run row13175Orientation.signs 9 0xa2969271213032a0a2969271a9402130a394))).map Grid.toRows)
private def box13175_15_gram24_run64 : Option (Grid 12) := box13175_15_gram24_run64Rows.map Grid.ofRows
private theorem box13175_15_gram24_run64_eq : (box13175_15_gram24_run32.bind (run row13175Orientation.signs 9 0xa2969271213032a0a2969271a9402130a394)) = box13175_15_gram24_run64 := by decide +kernel

private theorem box13175_15_gram24_run : box13175_15_gram23_left.bind (run row13175Orientation.signs 73 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296b875a394a3549271a94021308753974391439043324093b853b890b8b3a7b875a354a05442b387534210a0b4b3745374b07450747143b0437043904140312130) = box13175_15_gram24_run64 :=
  run_from_eq row13175Orientation.signs 32 41 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296b875a394a3549271a94021308753974391439043324093b853b890b8b3a7b875a354a05442b387534210a0b4b3745374b07450747143b0437043904140312130 box13175_15_gram24_run0_eq (run_from_eq row13175Orientation.signs 32 9 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296 box13175_15_gram24_run32_eq (box13175_15_gram24_run64_eq))

private def box13175_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram24_run64 0 0 4 7 (-73290347114859) false).map Grid.toRows)
private def box13175_15_gram24_left : Option (Grid 12) := box13175_15_gram24_leftRows.map Grid.ofRows
private theorem box13175_15_gram24_left_eq : splitChild? row13175Orientation.signs box13175_15_gram24_run64 0 0 4 7 (-73290347114859) false = box13175_15_gram24_left := by decide +kernel

private def box13175_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13175Orientation.signs box13175_15_gram24_run64 0 0 4 7 (-73290347114859) true).map Grid.toRows)
private def box13175_15_gram24_right : Option (Grid 12) := box13175_15_gram24_rightRows.map Grid.ofRows
private theorem box13175_15_gram24_right_eq : splitChild? row13175Orientation.signs box13175_15_gram24_run64 0 0 4 7 (-73290347114859) true = box13175_15_gram24_right := by decide +kernel

private def box13175_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram24_left.bind (run row13175Orientation.signs 32 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8a29621a5b8755374517450748753974391439043927132a0a9402130321093b8a5b754b7b3a753a721a5a1b4a0b4ba74a3745374b17491745174b07497437143))).map Grid.toRows)
private def box13175_15_gram25_run0 : Option (Grid 12) := box13175_15_gram25_run0Rows.map Grid.ofRows
private theorem box13175_15_gram25_run0_eq : (box13175_15_gram24_left.bind (run row13175Orientation.signs 32 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8a29621a5b8755374517450748753974391439043927132a0a9402130321093b8a5b754b7b3a753a721a5a1b4a0b4ba74a3745374b17491745174b07497437143)) = box13175_15_gram25_run0 := by decide +kernel

private def box13175_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram25_run0.bind (run row13175Orientation.signs 32 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8))).map Grid.toRows)
private def box13175_15_gram25_run32 : Option (Grid 12) := box13175_15_gram25_run32Rows.map Grid.ofRows
private theorem box13175_15_gram25_run32_eq : (box13175_15_gram25_run0.bind (run row13175Orientation.signs 32 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8)) = box13175_15_gram25_run32 := by decide +kernel

private def box13175_15_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram25_run32.bind (run row13175Orientation.signs 5 0xa5212130512032102197))).map Grid.toRows)
private def box13175_15_gram25_run64 : Option (Grid 12) := box13175_15_gram25_run64Rows.map Grid.ofRows
private theorem box13175_15_gram25_run64_eq : (box13175_15_gram25_run32.bind (run row13175Orientation.signs 5 0xa5212130512032102197)) = box13175_15_gram25_run64 := by decide +kernel

private theorem box13175_15_gram25_run : box13175_15_gram24_left.bind (run row13175Orientation.signs 69 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8a29621a5b8755374517450748753974391439043927132a0a9402130321093b8a5b754b7b3a753a721a5a1b4a0b4ba74a3745374b17491745174b07497437143) = box13175_15_gram25_run64 :=
  run_from_eq row13175Orientation.signs 32 37 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8a29621a5b8755374517450748753974391439043927132a0a9402130321093b8a5b754b7b3a753a721a5a1b4a0b4ba74a3745374b17491745174b07497437143 box13175_15_gram25_run0_eq (run_from_eq row13175Orientation.signs 32 5 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8 box13175_15_gram25_run32_eq (box13175_15_gram25_run64_eq))

def box13175_15_gram25 : Tree 12 := .close 69 0xa521213051203210219792a6a29697a47254a154429397439243914351a2a96292714271a2514231a9402130321093b892a6a29621a5b87587539743914390439271a251a940213093b8a29621a5b8755374517450748753974391439043927132a0a9402130321093b8a5b754b7b3a753a721a5a1b4a0b4ba74a3745374b17491745174b07497437143
private theorem box13175_15_gram25_checked : box13175_15_gram25.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box13175_15_gram25_run (by decide +kernel)

private def box13175_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram24_right.bind (run row13175Orientation.signs 2 0x74baba74))).map Grid.toRows)
private def box13175_15_gram26_run0 : Option (Grid 12) := box13175_15_gram26_run0Rows.map Grid.ofRows
private theorem box13175_15_gram26_run0_eq : (box13175_15_gram24_right.bind (run row13175Orientation.signs 2 0x74baba74)) = box13175_15_gram26_run0 := by decide +kernel

private theorem box13175_15_gram26_run : box13175_15_gram24_right.bind (run row13175Orientation.signs 2 0x74baba74) = box13175_15_gram26_run0 :=
  box13175_15_gram26_run0_eq

def box13175_15_gram26 : Tree 12 := .close 2 0x74baba74
private theorem box13175_15_gram26_checked : box13175_15_gram26.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box13175_15_gram26_run (by decide +kernel)

def box13175_15_gram24 : Tree 12 := .split 73 0xa2969271213032a0a2969271a9402130a39497439143904332a0a2969271213093b8b3a7b875a394a354a05487539743914332a093b8b3a753a7a296a3949271a94021309043504332a093b853b8b3a7a296b875a394a3549271a94021308753974391439043324093b853b890b8b3a7b875a354a05442b387534210a0b4b3745374b07450747143b0437043904140312130 4 7 (-73290347114859) box13175_15_gram25 box13175_15_gram26
private theorem box13175_15_gram24_checked : box13175_15_gram24.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box13175_15_gram24_run box13175_15_gram24_left_eq box13175_15_gram24_right_eq box13175_15_gram25_checked box13175_15_gram26_checked

private def box13175_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram23_right.bind (run row13175Orientation.signs 32 0x92a6a25442b3924354a24231a94032402130b2a742a7a296a0b4b07492434231a94032402130a0b49043703242313240213093b8423193403240421090b84273b043904140312130))).map Grid.toRows)
private def box13175_15_gram27_run0 : Option (Grid 12) := box13175_15_gram27_run0Rows.map Grid.ofRows
private theorem box13175_15_gram27_run0_eq : (box13175_15_gram23_right.bind (run row13175Orientation.signs 32 0x92a6a25442b3924354a24231a94032402130b2a742a7a296a0b4b07492434231a94032402130a0b49043703242313240213093b8423193403240421090b84273b043904140312130)) = box13175_15_gram27_run0 := by decide +kernel

private def box13175_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13175_15_gram27_run0.bind (run row13175Orientation.signs 4 0x92a6a25442b39243))).map Grid.toRows)
private def box13175_15_gram27_run32 : Option (Grid 12) := box13175_15_gram27_run32Rows.map Grid.ofRows
private theorem box13175_15_gram27_run32_eq : (box13175_15_gram27_run0.bind (run row13175Orientation.signs 4 0x92a6a25442b39243)) = box13175_15_gram27_run32 := by decide +kernel

private theorem box13175_15_gram27_run : box13175_15_gram23_right.bind (run row13175Orientation.signs 36 0x92a6a25442b3924354a24231a94032402130b2a742a7a296a0b4b07492434231a94032402130a0b49043703242313240213093b8423193403240421090b84273b043904140312130) = box13175_15_gram27_run32 :=
  run_from_eq row13175Orientation.signs 32 4 0x92a6a25442b3924354a24231a94032402130b2a742a7a296a0b4b07492434231a94032402130a0b49043703242313240213093b8423193403240421090b84273b043904140312130 box13175_15_gram27_run0_eq (box13175_15_gram27_run32_eq)

def box13175_15_gram27 : Tree 12 := .close 36 0x92a6a25442b3924354a24231a94032402130b2a742a7a296a0b4b07492434231a94032402130a0b49043703242313240213093b8423193403240421090b84273b043904140312130
private theorem box13175_15_gram27_checked : box13175_15_gram27.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box13175_15_gram27_run (by decide +kernel)

def box13175_15_gram23 : Tree 12 := .split 11 0x74a5a5b7b1a7ba7474a5b0545140a5b754a797b4ba74 3 4 (88633859279817) box13175_15_gram24 box13175_15_gram27
private theorem box13175_15_gram23_checked : box13175_15_gram23.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram19_right = true :=
  Tree.checkToFrom_split_eq box13175_15_gram23_run box13175_15_gram23_left_eq box13175_15_gram23_right_eq box13175_15_gram24_checked box13175_15_gram27_checked

def box13175_15_gram19 : Tree 12 := .split 2 0x32704031 4 7 (-84154388221791) box13175_15_gram20 box13175_15_gram23
theorem box13175_15_gram19_checked : box13175_15_gram19.checkToFrom row13175Orientation.signs (fun _ => false) box13175_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box13175_15_gram19_run box13175_15_gram19_left_eq box13175_15_gram19_right_eq box13175_15_gram20_checked box13175_15_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
