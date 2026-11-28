module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8141Box13.Bounds

/-! # Gram checks for row 8141 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box8141_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram83_left.bind (run row8141Orientation.signs 6 0xb0626071b19776b140717031))).map Grid.toRows)
private def box8141_13_gram84_run0 : Option (Grid 12) := box8141_13_gram84_run0Rows.map Grid.ofRows
private theorem box8141_13_gram84_run0_eq : (box8141_13_gram83_left.bind (run row8141Orientation.signs 6 0xb0626071b19776b140717031)) = box8141_13_gram84_run0 := by decide +kernel

private theorem box8141_13_gram84_run : box8141_13_gram83_left.bind (run row8141Orientation.signs 6 0xb0626071b19776b140717031) = box8141_13_gram84_run0 :=
  box8141_13_gram84_run0_eq

private def box8141_13_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram84_run0 0 0 1 9 (133442757744844) false).map Grid.toRows)
private def box8141_13_gram84_left : Option (Grid 12) := box8141_13_gram84_leftRows.map Grid.ofRows
private theorem box8141_13_gram84_left_eq : splitChild? row8141Orientation.signs box8141_13_gram84_run0 0 0 1 9 (133442757744844) false = box8141_13_gram84_left := by decide +kernel

private def box8141_13_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram84_run0 0 0 1 9 (133442757744844) true).map Grid.toRows)
private def box8141_13_gram84_right : Option (Grid 12) := box8141_13_gram84_rightRows.map Grid.ofRows
private theorem box8141_13_gram84_right_eq : splitChild? row8141Orientation.signs box8141_13_gram84_run0 0 0 1 9 (133442757744844) true = box8141_13_gram84_right := by decide +kernel

private def box8141_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram84_left.bind (run row8141Orientation.signs 10 0x72b6b2a5a28582b6b2767240b198817474919041))).map Grid.toRows)
private def box8141_13_gram85_run0 : Option (Grid 12) := box8141_13_gram85_run0Rows.map Grid.ofRows
private theorem box8141_13_gram85_run0_eq : (box8141_13_gram84_left.bind (run row8141Orientation.signs 10 0x72b6b2a5a28582b6b2767240b198817474919041)) = box8141_13_gram85_run0 := by decide +kernel

private theorem box8141_13_gram85_run : box8141_13_gram84_left.bind (run row8141Orientation.signs 10 0x72b6b2a5a28582b6b2767240b198817474919041) = box8141_13_gram85_run0 :=
  box8141_13_gram85_run0_eq

private def box8141_13_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram85_run0 0 0 1 7 (57565876158163) false).map Grid.toRows)
private def box8141_13_gram85_left : Option (Grid 12) := box8141_13_gram85_leftRows.map Grid.ofRows
private theorem box8141_13_gram85_left_eq : splitChild? row8141Orientation.signs box8141_13_gram85_run0 0 0 1 7 (57565876158163) false = box8141_13_gram85_left := by decide +kernel

private def box8141_13_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram85_run0 0 0 1 7 (57565876158163) true).map Grid.toRows)
private def box8141_13_gram85_right : Option (Grid 12) := box8141_13_gram85_rightRows.map Grid.ofRows
private theorem box8141_13_gram85_right_eq : splitChild? row8141Orientation.signs box8141_13_gram85_run0 0 0 1 7 (57565876158163) true = box8141_13_gram85_right := by decide +kernel

private def box8141_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram85_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a29592639371637176b9a9b896b793b763b7a29772b6b2a592a5a28561946174986476b19671b371b37072403240a9b896b78276617498648764b17376b196714371b0714071b32121707240324076b996b7b197b2769674617476b17491437140717031))).map Grid.toRows)
private def box8141_13_gram86_run0 : Option (Grid 12) := box8141_13_gram86_run0Rows.map Grid.ofRows
private theorem box8141_13_gram86_run0_eq : (box8141_13_gram85_left.bind (run row8141Orientation.signs 32 0x72b6b2a5a29592639371637176b9a9b896b793b763b7a29772b6b2a592a5a28561946174986476b19671b371b37072403240a9b896b78276617498648764b17376b196714371b0714071b32121707240324076b996b7b197b2769674617476b17491437140717031)) = box8141_13_gram86_run0 := by decide +kernel

private def box8141_13_gram86_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram86_run0.bind (run row8141Orientation.signs 20 0x72b6b2a5a29592639371637176b9a9b896b793b763b7a29772b6b2a592a5a28561946174986476b1))).map Grid.toRows)
private def box8141_13_gram86_run32 : Option (Grid 12) := box8141_13_gram86_run32Rows.map Grid.ofRows
private theorem box8141_13_gram86_run32_eq : (box8141_13_gram86_run0.bind (run row8141Orientation.signs 20 0x72b6b2a5a29592639371637176b9a9b896b793b763b7a29772b6b2a592a5a28561946174986476b1)) = box8141_13_gram86_run32 := by decide +kernel

private theorem box8141_13_gram86_run : box8141_13_gram85_left.bind (run row8141Orientation.signs 52 0x72b6b2a5a29592639371637176b9a9b896b793b763b7a29772b6b2a592a5a28561946174986476b19671b371b37072403240a9b896b78276617498648764b17376b196714371b0714071b32121707240324076b996b7b197b2769674617476b17491437140717031) = box8141_13_gram86_run32 :=
  run_from_eq row8141Orientation.signs 32 20 0x72b6b2a5a29592639371637176b9a9b896b793b763b7a29772b6b2a592a5a28561946174986476b19671b371b37072403240a9b896b78276617498648764b17376b196714371b0714071b32121707240324076b996b7b197b2769674617476b17491437140717031 box8141_13_gram86_run0_eq (box8141_13_gram86_run32_eq)

def box8141_13_gram86 : Tree 12 := .close 52 0x72b6b2a5a29592639371637176b9a9b896b793b763b7a29772b6b2a592a5a28561946174986476b19671b371b37072403240a9b896b78276617498648764b17376b196714371b0714071b32121707240324076b996b7b197b2769674617476b17491437140717031
private theorem box8141_13_gram86_checked : box8141_13_gram86.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram85_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram86_run (by decide +kernel)

private def box8141_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram85_right.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b782b672b6b276b2a5a285817461748764806296b176b1907160719041724051b9b19782b6b276b194b17376b14071b470b3707240b197b0977491907140717031))).map Grid.toRows)
private def box8141_13_gram87_run0 : Option (Grid 12) := box8141_13_gram87_run0Rows.map Grid.ofRows
private theorem box8141_13_gram87_run0_eq : (box8141_13_gram85_right.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b782b672b6b276b2a5a285817461748764806296b176b1907160719041724051b9b19782b6b276b194b17376b14071b470b3707240b197b0977491907140717031)) = box8141_13_gram87_run0 := by decide +kernel

private def box8141_13_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram87_run0.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b7))).map Grid.toRows)
private def box8141_13_gram87_run32 : Option (Grid 12) := box8141_13_gram87_run32Rows.map Grid.ofRows
private theorem box8141_13_gram87_run32_eq : (box8141_13_gram87_run0.bind (run row8141Orientation.signs 32 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b7)) = box8141_13_gram87_run32 := by decide +kernel

private def box8141_13_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram87_run32.bind (run row8141Orientation.signs 5 0xa684a671a480a470a170))).map Grid.toRows)
private def box8141_13_gram87_run64 : Option (Grid 12) := box8141_13_gram87_run64Rows.map Grid.ofRows
private theorem box8141_13_gram87_run64_eq : (box8141_13_gram87_run32.bind (run row8141Orientation.signs 5 0xa684a671a480a470a170)) = box8141_13_gram87_run64 := by decide +kernel

private theorem box8141_13_gram87_run : box8141_13_gram85_right.bind (run row8141Orientation.signs 69 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b782b672b6b276b2a5a285817461748764806296b176b1907160719041724051b9b19782b6b276b194b17376b14071b470b3707240b197b0977491907140717031) = box8141_13_gram87_run64 :=
  run_from_eq row8141Orientation.signs 32 37 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b782b672b6b276b2a5a285817461748764806296b176b1907160719041724051b9b19782b6b276b194b17376b14071b470b3707240b197b0977491907140717031 box8141_13_gram87_run0_eq (run_from_eq row8141Orientation.signs 32 5 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b7 box8141_13_gram87_run32_eq (box8141_13_gram87_run64_eq))

def box8141_13_gram87 : Tree 12 := .close 69 0xa684a671a480a470a17080a7a097a05276b1a2718071217087b9a9b8a1b8509772b6b2a5a1848164a27121707520509872b6a1b5b2a5a2856194986451b28062506280716071217096b782b672b6b276b2a5a285817461748764806296b176b1907160719041724051b9b19782b6b276b194b17376b14071b470b3707240b197b0977491907140717031
private theorem box8141_13_gram87_checked : box8141_13_gram87.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram85_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram87_run (by decide +kernel)

def box8141_13_gram85 : Tree 12 := .split 10 0x72b6b2a5a28582b6b2767240b198817474919041 1 7 (57565876158163) box8141_13_gram86 box8141_13_gram87
private theorem box8141_13_gram85_checked : box8141_13_gram85.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram84_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram85_run box8141_13_gram85_left_eq box8141_13_gram85_right_eq box8141_13_gram86_checked box8141_13_gram87_checked

private def box8141_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram84_right.bind (run row8141Orientation.signs 24 0x81968062607196b782b6b27676b1619496b776b1b1946194b47196b7b19476b1b471b194b4716370b194b470b071b197))).map Grid.toRows)
private def box8141_13_gram88_run0 : Option (Grid 12) := box8141_13_gram88_run0Rows.map Grid.ofRows
private theorem box8141_13_gram88_run0_eq : (box8141_13_gram84_right.bind (run row8141Orientation.signs 24 0x81968062607196b782b6b27676b1619496b776b1b1946194b47196b7b19476b1b471b194b4716370b194b470b071b197)) = box8141_13_gram88_run0 := by decide +kernel

private theorem box8141_13_gram88_run : box8141_13_gram84_right.bind (run row8141Orientation.signs 24 0x81968062607196b782b6b27676b1619496b776b1b1946194b47196b7b19476b1b471b194b4716370b194b470b071b197) = box8141_13_gram88_run0 :=
  box8141_13_gram88_run0_eq

private def box8141_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram88_run0 0 0 1 7 (57565876158163) false).map Grid.toRows)
private def box8141_13_gram88_left : Option (Grid 12) := box8141_13_gram88_leftRows.map Grid.ofRows
private theorem box8141_13_gram88_left_eq : splitChild? row8141Orientation.signs box8141_13_gram88_run0 0 0 1 7 (57565876158163) false = box8141_13_gram88_left := by decide +kernel

private def box8141_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram88_run0 0 0 1 7 (57565876158163) true).map Grid.toRows)
private def box8141_13_gram88_right : Option (Grid 12) := box8141_13_gram88_rightRows.map Grid.ofRows
private theorem box8141_13_gram88_right_eq : splitChild? row8141Orientation.signs box8141_13_gram88_run0 0 0 1 7 (57565876158163) true = box8141_13_gram88_right := by decide +kernel

private def box8141_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram88_left.bind (run row8141Orientation.signs 20 0x96b772b6b2a5a285806282b6b276506276b160719041724050b8b19776b18091b071907140717031))).map Grid.toRows)
private def box8141_13_gram89_run0 : Option (Grid 12) := box8141_13_gram89_run0Rows.map Grid.ofRows
private theorem box8141_13_gram89_run0_eq : (box8141_13_gram88_left.bind (run row8141Orientation.signs 20 0x96b772b6b2a5a285806282b6b276506276b160719041724050b8b19776b18091b071907140717031)) = box8141_13_gram89_run0 := by decide +kernel

private theorem box8141_13_gram89_run : box8141_13_gram88_left.bind (run row8141Orientation.signs 20 0x96b772b6b2a5a285806282b6b276506276b160719041724050b8b19776b18091b071907140717031) = box8141_13_gram89_run0 :=
  box8141_13_gram89_run0_eq

private def box8141_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram89_run0 0 0 1 9 (138392423278239) false).map Grid.toRows)
private def box8141_13_gram89_left : Option (Grid 12) := box8141_13_gram89_leftRows.map Grid.ofRows
private theorem box8141_13_gram89_left_eq : splitChild? row8141Orientation.signs box8141_13_gram89_run0 0 0 1 9 (138392423278239) false = box8141_13_gram89_left := by decide +kernel

private def box8141_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram89_run0 0 0 1 9 (138392423278239) true).map Grid.toRows)
private def box8141_13_gram89_right : Option (Grid 12) := box8141_13_gram89_rightRows.map Grid.ofRows
private theorem box8141_13_gram89_right_eq : splitChild? row8141Orientation.signs box8141_13_gram89_run0 0 0 1 9 (138392423278239) true = box8141_13_gram89_right := by decide +kernel

private def box8141_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram89_left.bind (run row8141Orientation.signs 32 0x50b25092b072b06292716071b26172619241217072b621b6b2a592a56174ba71a27190719041a9b8a1b874a8a1b5a1848764816451b276b14071217051b95098b19761946174749180919041))).map Grid.toRows)
private def box8141_13_gram90_run0 : Option (Grid 12) := box8141_13_gram90_run0Rows.map Grid.ofRows
private theorem box8141_13_gram90_run0_eq : (box8141_13_gram89_left.bind (run row8141Orientation.signs 32 0x50b25092b072b06292716071b26172619241217072b621b6b2a592a56174ba71a27190719041a9b8a1b874a8a1b5a1848764816451b276b14071217051b95098b19761946174749180919041)) = box8141_13_gram90_run0 := by decide +kernel

private def box8141_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram90_run0.bind (run row8141Orientation.signs 6 0x50b25092b072b06292716071))).map Grid.toRows)
private def box8141_13_gram90_run32 : Option (Grid 12) := box8141_13_gram90_run32Rows.map Grid.ofRows
private theorem box8141_13_gram90_run32_eq : (box8141_13_gram90_run0.bind (run row8141Orientation.signs 6 0x50b25092b072b06292716071)) = box8141_13_gram90_run32 := by decide +kernel

private theorem box8141_13_gram90_run : box8141_13_gram89_left.bind (run row8141Orientation.signs 38 0x50b25092b072b06292716071b26172619241217072b621b6b2a592a56174ba71a27190719041a9b8a1b874a8a1b5a1848764816451b276b14071217051b95098b19761946174749180919041) = box8141_13_gram90_run32 :=
  run_from_eq row8141Orientation.signs 32 6 0x50b25092b072b06292716071b26172619241217072b621b6b2a592a56174ba71a27190719041a9b8a1b874a8a1b5a1848764816451b276b14071217051b95098b19761946174749180919041 box8141_13_gram90_run0_eq (box8141_13_gram90_run32_eq)

def box8141_13_gram90 : Tree 12 := .close 38 0x50b25092b072b06292716071b26172619241217072b621b6b2a592a56174ba71a27190719041a9b8a1b874a8a1b5a1848764816451b276b14071217051b95098b19761946174749180919041
private theorem box8141_13_gram90_checked : box8141_13_gram90.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram90_run (by decide +kernel)

private def box8141_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram89_right.bind (run row8141Orientation.signs 32 0xa1b592a5a28551907540a9b85198986454935362506296b782b6816476b163716071b27661943240652053b996b793b776b15491b371437140715190b37051b85098b197b19496747491809193719071))).map Grid.toRows)
private def box8141_13_gram91_run0 : Option (Grid 12) := box8141_13_gram91_run0Rows.map Grid.ofRows
private theorem box8141_13_gram91_run0_eq : (box8141_13_gram89_right.bind (run row8141Orientation.signs 32 0xa1b592a5a28551907540a9b85198986454935362506296b782b6816476b163716071b27661943240652053b996b793b776b15491b371437140715190b37051b85098b197b19496747491809193719071)) = box8141_13_gram91_run0 := by decide +kernel

private def box8141_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram91_run0.bind (run row8141Orientation.signs 8 0xa1b592a5a28551907540a9b851989864))).map Grid.toRows)
private def box8141_13_gram91_run32 : Option (Grid 12) := box8141_13_gram91_run32Rows.map Grid.ofRows
private theorem box8141_13_gram91_run32_eq : (box8141_13_gram91_run0.bind (run row8141Orientation.signs 8 0xa1b592a5a28551907540a9b851989864)) = box8141_13_gram91_run32 := by decide +kernel

private theorem box8141_13_gram91_run : box8141_13_gram89_right.bind (run row8141Orientation.signs 40 0xa1b592a5a28551907540a9b85198986454935362506296b782b6816476b163716071b27661943240652053b996b793b776b15491b371437140715190b37051b85098b197b19496747491809193719071) = box8141_13_gram91_run32 :=
  run_from_eq row8141Orientation.signs 32 8 0xa1b592a5a28551907540a9b85198986454935362506296b782b6816476b163716071b27661943240652053b996b793b776b15491b371437140715190b37051b85098b197b19496747491809193719071 box8141_13_gram91_run0_eq (box8141_13_gram91_run32_eq)

private def box8141_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram91_run32 0 0 1 7 (54577517752579) false).map Grid.toRows)
private def box8141_13_gram91_left : Option (Grid 12) := box8141_13_gram91_leftRows.map Grid.ofRows
private theorem box8141_13_gram91_left_eq : splitChild? row8141Orientation.signs box8141_13_gram91_run32 0 0 1 7 (54577517752579) false = box8141_13_gram91_left := by decide +kernel

private def box8141_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram91_run32 0 0 1 7 (54577517752579) true).map Grid.toRows)
private def box8141_13_gram91_right : Option (Grid 12) := box8141_13_gram91_rightRows.map Grid.ofRows
private theorem box8141_13_gram91_right_eq : splitChild? row8141Orientation.signs box8141_13_gram91_run32 0 0 1 7 (54577517752579) true = box8141_13_gram91_right := by decide +kernel

private def box8141_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram91_left.bind (run row8141Orientation.signs 29 0x2195926351b26371b261519021707240324096b793b772b6b2a576b1b3714371a2714071904121707240b19772b6b2a561747491937140717031))).map Grid.toRows)
private def box8141_13_gram92_run0 : Option (Grid 12) := box8141_13_gram92_run0Rows.map Grid.ofRows
private theorem box8141_13_gram92_run0_eq : (box8141_13_gram91_left.bind (run row8141Orientation.signs 29 0x2195926351b26371b261519021707240324096b793b772b6b2a576b1b3714371a2714071904121707240b19772b6b2a561747491937140717031)) = box8141_13_gram92_run0 := by decide +kernel

private theorem box8141_13_gram92_run : box8141_13_gram91_left.bind (run row8141Orientation.signs 29 0x2195926351b26371b261519021707240324096b793b772b6b2a576b1b3714371a2714071904121707240b19772b6b2a561747491937140717031) = box8141_13_gram92_run0 :=
  box8141_13_gram92_run0_eq

def box8141_13_gram92 : Tree 12 := .close 29 0x2195926351b26371b261519021707240324096b793b772b6b2a576b1b3714371a2714071904121707240b19772b6b2a561747491937140717031
private theorem box8141_13_gram92_checked : box8141_13_gram92.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram91_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram92_run (by decide +kernel)

private def box8141_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram91_right.bind (run row8141Orientation.signs 32 0xba52ba71a271b261a17021707210a1b872b6a1b5b2a5a29521956174a073924351b2a05276b150914371a271b261519021707240324051b85098b197a3877295a3746174876483649243506276b1749193718371637143719071607140717031))).map Grid.toRows)
private def box8141_13_gram93_run0 : Option (Grid 12) := box8141_13_gram93_run0Rows.map Grid.ofRows
private theorem box8141_13_gram93_run0_eq : (box8141_13_gram91_right.bind (run row8141Orientation.signs 32 0xba52ba71a271b261a17021707210a1b872b6a1b5b2a5a29521956174a073924351b2a05276b150914371a271b261519021707240324051b85098b197a3877295a3746174876483649243506276b1749193718371637143719071607140717031)) = box8141_13_gram93_run0 := by decide +kernel

private def box8141_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram93_run0.bind (run row8141Orientation.signs 16 0xba52ba71a271b261a17021707210a1b872b6a1b5b2a5a29521956174a0739243))).map Grid.toRows)
private def box8141_13_gram93_run32 : Option (Grid 12) := box8141_13_gram93_run32Rows.map Grid.ofRows
private theorem box8141_13_gram93_run32_eq : (box8141_13_gram93_run0.bind (run row8141Orientation.signs 16 0xba52ba71a271b261a17021707210a1b872b6a1b5b2a5a29521956174a0739243)) = box8141_13_gram93_run32 := by decide +kernel

private theorem box8141_13_gram93_run : box8141_13_gram91_right.bind (run row8141Orientation.signs 48 0xba52ba71a271b261a17021707210a1b872b6a1b5b2a5a29521956174a073924351b2a05276b150914371a271b261519021707240324051b85098b197a3877295a3746174876483649243506276b1749193718371637143719071607140717031) = box8141_13_gram93_run32 :=
  run_from_eq row8141Orientation.signs 32 16 0xba52ba71a271b261a17021707210a1b872b6a1b5b2a5a29521956174a073924351b2a05276b150914371a271b261519021707240324051b85098b197a3877295a3746174876483649243506276b1749193718371637143719071607140717031 box8141_13_gram93_run0_eq (box8141_13_gram93_run32_eq)

def box8141_13_gram93 : Tree 12 := .close 48 0xba52ba71a271b261a17021707210a1b872b6a1b5b2a5a29521956174a073924351b2a05276b150914371a271b261519021707240324051b85098b197a3877295a3746174876483649243506276b1749193718371637143719071607140717031
private theorem box8141_13_gram93_checked : box8141_13_gram93.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram91_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram93_run (by decide +kernel)

def box8141_13_gram91 : Tree 12 := .split 40 0xa1b592a5a28551907540a9b85198986454935362506296b782b6816476b163716071b27661943240652053b996b793b776b15491b371437140715190b37051b85098b197b19496747491809193719071 1 7 (54577517752579) box8141_13_gram92 box8141_13_gram93
private theorem box8141_13_gram91_checked : box8141_13_gram91.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram91_run box8141_13_gram91_left_eq box8141_13_gram91_right_eq box8141_13_gram92_checked box8141_13_gram93_checked

def box8141_13_gram89 : Tree 12 := .split 20 0x96b772b6b2a5a285806282b6b276506276b160719041724050b8b19776b18091b071907140717031 1 9 (138392423278239) box8141_13_gram90 box8141_13_gram91
private theorem box8141_13_gram89_checked : box8141_13_gram89.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram89_run box8141_13_gram89_left_eq box8141_13_gram89_right_eq box8141_13_gram90_checked box8141_13_gram91_checked

private def box8141_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram88_right.bind (run row8141Orientation.signs 16 0xb2a592a5a2855062a9b882b6b276724051b890b7b1974371b071607140717031))).map Grid.toRows)
private def box8141_13_gram94_run0 : Option (Grid 12) := box8141_13_gram94_run0Rows.map Grid.ofRows
private theorem box8141_13_gram94_run0_eq : (box8141_13_gram88_right.bind (run row8141Orientation.signs 16 0xb2a592a5a2855062a9b882b6b276724051b890b7b1974371b071607140717031)) = box8141_13_gram94_run0 := by decide +kernel

private theorem box8141_13_gram94_run : box8141_13_gram88_right.bind (run row8141Orientation.signs 16 0xb2a592a5a2855062a9b882b6b276724051b890b7b1974371b071607140717031) = box8141_13_gram94_run0 :=
  box8141_13_gram94_run0_eq

private def box8141_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram94_run0 0 0 1 9 (138392423278239) false).map Grid.toRows)
private def box8141_13_gram94_left : Option (Grid 12) := box8141_13_gram94_leftRows.map Grid.ofRows
private theorem box8141_13_gram94_left_eq : splitChild? row8141Orientation.signs box8141_13_gram94_run0 0 0 1 9 (138392423278239) false = box8141_13_gram94_left := by decide +kernel

private def box8141_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram94_run0 0 0 1 9 (138392423278239) true).map Grid.toRows)
private def box8141_13_gram94_right : Option (Grid 12) := box8141_13_gram94_rightRows.map Grid.ofRows
private theorem box8141_13_gram94_right_eq : splitChild? row8141Orientation.signs box8141_13_gram94_run0 0 0 1 9 (138392423278239) true = box8141_13_gram94_right := by decide +kernel

private def box8141_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram94_left.bind (run row8141Orientation.signs 20 0xa1b5a1848164a9b851986194986496b7816476b172b6a285619496b782b6b27676b1b19496747491))).map Grid.toRows)
private def box8141_13_gram95_run0 : Option (Grid 12) := box8141_13_gram95_run0Rows.map Grid.ofRows
private theorem box8141_13_gram95_run0_eq : (box8141_13_gram94_left.bind (run row8141Orientation.signs 20 0xa1b5a1848164a9b851986194986496b7816476b172b6a285619496b782b6b27676b1b19496747491)) = box8141_13_gram95_run0 := by decide +kernel

private theorem box8141_13_gram95_run : box8141_13_gram94_left.bind (run row8141Orientation.signs 20 0xa1b5a1848164a9b851986194986496b7816476b172b6a285619496b782b6b27676b1b19496747491) = box8141_13_gram95_run0 :=
  box8141_13_gram95_run0_eq

private def box8141_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram95_run0 0 0 1 7 (60554234563746) false).map Grid.toRows)
private def box8141_13_gram95_left : Option (Grid 12) := box8141_13_gram95_leftRows.map Grid.ofRows
private theorem box8141_13_gram95_left_eq : splitChild? row8141Orientation.signs box8141_13_gram95_run0 0 0 1 7 (60554234563746) false = box8141_13_gram95_left := by decide +kernel

private def box8141_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8141Orientation.signs box8141_13_gram95_run0 0 0 1 7 (60554234563746) true).map Grid.toRows)
private def box8141_13_gram95_right : Option (Grid 12) := box8141_13_gram95_rightRows.map Grid.ofRows
private theorem box8141_13_gram95_right_eq : splitChild? row8141Orientation.signs box8141_13_gram95_run0 0 0 1 7 (60554234563746) true = box8141_13_gram95_right := by decide +kernel

private def box8141_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram95_left.bind (run row8141Orientation.signs 15 0x64a8a671a1b8a1b56174816451b276b12170b197b276617476b174917031))).map Grid.toRows)
private def box8141_13_gram96_run0 : Option (Grid 12) := box8141_13_gram96_run0Rows.map Grid.ofRows
private theorem box8141_13_gram96_run0_eq : (box8141_13_gram95_left.bind (run row8141Orientation.signs 15 0x64a8a671a1b8a1b56174816451b276b12170b197b276617476b174917031)) = box8141_13_gram96_run0 := by decide +kernel

private theorem box8141_13_gram96_run : box8141_13_gram95_left.bind (run row8141Orientation.signs 15 0x64a8a671a1b8a1b56174816451b276b12170b197b276617476b174917031) = box8141_13_gram96_run0 :=
  box8141_13_gram96_run0_eq

def box8141_13_gram96 : Tree 12 := .close 15 0x64a8a671a1b8a1b56174816451b276b12170b197b276617476b174917031
private theorem box8141_13_gram96_checked : box8141_13_gram96.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram95_left = true :=
  Tree.checkToFrom_close_eq box8141_13_gram96_run (by decide +kernel)

private def box8141_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram95_right.bind (run row8141Orientation.signs 32 0x2195924351b24371b261519021707240324074a8b2a572958764924376b150914371a2714071904151902170724032407520509890b7b19772b6b2a592a550627491809150919371437190718071607140717031))).map Grid.toRows)
private def box8141_13_gram97_run0 : Option (Grid 12) := box8141_13_gram97_run0Rows.map Grid.ofRows
private theorem box8141_13_gram97_run0_eq : (box8141_13_gram95_right.bind (run row8141Orientation.signs 32 0x2195924351b24371b261519021707240324074a8b2a572958764924376b150914371a2714071904151902170724032407520509890b7b19772b6b2a592a550627491809150919371437190718071607140717031)) = box8141_13_gram97_run0 := by decide +kernel

private def box8141_13_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram97_run0.bind (run row8141Orientation.signs 10 0x2195924351b24371b261519021707240324074a8))).map Grid.toRows)
private def box8141_13_gram97_run32 : Option (Grid 12) := box8141_13_gram97_run32Rows.map Grid.ofRows
private theorem box8141_13_gram97_run32_eq : (box8141_13_gram97_run0.bind (run row8141Orientation.signs 10 0x2195924351b24371b261519021707240324074a8)) = box8141_13_gram97_run32 := by decide +kernel

private theorem box8141_13_gram97_run : box8141_13_gram95_right.bind (run row8141Orientation.signs 42 0x2195924351b24371b261519021707240324074a8b2a572958764924376b150914371a2714071904151902170724032407520509890b7b19772b6b2a592a550627491809150919371437190718071607140717031) = box8141_13_gram97_run32 :=
  run_from_eq row8141Orientation.signs 32 10 0x2195924351b24371b261519021707240324074a8b2a572958764924376b150914371a2714071904151902170724032407520509890b7b19772b6b2a592a550627491809150919371437190718071607140717031 box8141_13_gram97_run0_eq (box8141_13_gram97_run32_eq)

def box8141_13_gram97 : Tree 12 := .close 42 0x2195924351b24371b261519021707240324074a8b2a572958764924376b150914371a2714071904151902170724032407520509890b7b19772b6b2a592a550627491809150919371437190718071607140717031
private theorem box8141_13_gram97_checked : box8141_13_gram97.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram95_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram97_run (by decide +kernel)

def box8141_13_gram95 : Tree 12 := .split 20 0xa1b5a1848164a9b851986194986496b7816476b172b6a285619496b782b6b27676b1b19496747491 1 7 (60554234563746) box8141_13_gram96 box8141_13_gram97
private theorem box8141_13_gram95_checked : box8141_13_gram95.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram94_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram95_run box8141_13_gram95_left_eq box8141_13_gram95_right_eq box8141_13_gram96_checked box8141_13_gram97_checked

private def box8141_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram94_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195924351b24371a271b2615190217072403240a9b874a8a1b5729598648764924396b176b175b15091437140715190324051b8b197b194967474915091409193719071))).map Grid.toRows)
private def box8141_13_gram98_run0 : Option (Grid 12) := box8141_13_gram98_run0Rows.map Grid.ofRows
private theorem box8141_13_gram98_run0_eq : (box8141_13_gram94_right.bind (run row8141Orientation.signs 32 0x721072b6b2a5a2952195924351b24371a271b2615190217072403240a9b874a8a1b5729598648764924396b176b175b15091437140715190324051b8b197b194967474915091409193719071)) = box8141_13_gram98_run0 := by decide +kernel

private def box8141_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8141_13_gram98_run0.bind (run row8141Orientation.signs 6 0x721072b6b2a5a29521959243))).map Grid.toRows)
private def box8141_13_gram98_run32 : Option (Grid 12) := box8141_13_gram98_run32Rows.map Grid.ofRows
private theorem box8141_13_gram98_run32_eq : (box8141_13_gram98_run0.bind (run row8141Orientation.signs 6 0x721072b6b2a5a29521959243)) = box8141_13_gram98_run32 := by decide +kernel

private theorem box8141_13_gram98_run : box8141_13_gram94_right.bind (run row8141Orientation.signs 38 0x721072b6b2a5a2952195924351b24371a271b2615190217072403240a9b874a8a1b5729598648764924396b176b175b15091437140715190324051b8b197b194967474915091409193719071) = box8141_13_gram98_run32 :=
  run_from_eq row8141Orientation.signs 32 6 0x721072b6b2a5a2952195924351b24371a271b2615190217072403240a9b874a8a1b5729598648764924396b176b175b15091437140715190324051b8b197b194967474915091409193719071 box8141_13_gram98_run0_eq (box8141_13_gram98_run32_eq)

def box8141_13_gram98 : Tree 12 := .close 38 0x721072b6b2a5a2952195924351b24371a271b2615190217072403240a9b874a8a1b5729598648764924396b176b175b15091437140715190324051b8b197b194967474915091409193719071
private theorem box8141_13_gram98_checked : box8141_13_gram98.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box8141_13_gram98_run (by decide +kernel)

def box8141_13_gram94 : Tree 12 := .split 16 0xb2a592a5a2855062a9b882b6b276724051b890b7b1974371b071607140717031 1 9 (138392423278239) box8141_13_gram95 box8141_13_gram98
private theorem box8141_13_gram94_checked : box8141_13_gram94.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram94_run box8141_13_gram94_left_eq box8141_13_gram94_right_eq box8141_13_gram95_checked box8141_13_gram98_checked

def box8141_13_gram88 : Tree 12 := .split 24 0x81968062607196b782b6b27676b1619496b776b1b1946194b47196b7b19476b1b471b194b4716370b194b470b071b197 1 7 (57565876158163) box8141_13_gram89 box8141_13_gram94
private theorem box8141_13_gram88_checked : box8141_13_gram88.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram84_right = true :=
  Tree.checkToFrom_split_eq box8141_13_gram88_run box8141_13_gram88_left_eq box8141_13_gram88_right_eq box8141_13_gram89_checked box8141_13_gram94_checked

def box8141_13_gram84 : Tree 12 := .split 6 0xb0626071b19776b140717031 1 9 (133442757744844) box8141_13_gram85 box8141_13_gram88
theorem box8141_13_gram84_checked : box8141_13_gram84.checkToFrom row8141Orientation.signs (fun _ => false) box8141_13_gram83_left = true :=
  Tree.checkToFrom_split_eq box8141_13_gram84_run box8141_13_gram84_left_eq box8141_13_gram84_right_eq box8141_13_gram85_checked box8141_13_gram88_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
