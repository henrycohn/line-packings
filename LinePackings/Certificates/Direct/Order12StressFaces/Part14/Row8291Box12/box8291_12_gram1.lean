module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8291Box12.Bounds

/-! # Gram checks for row 8291 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8291_12_gram1_run : box8291_12_gram0_left.bind (run row8291Orientation.signs 0 0x0) = box8291_12_gram0_left :=
  run_from_zero row8291Orientation.signs 0 box8291_12_gram0_left

private def box8291_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram0_left 0 0 0 4 (81729521514790) false).map Grid.toRows)
private def box8291_12_gram1_left : Option (Grid 12) := box8291_12_gram1_leftRows.map Grid.ofRows
private theorem box8291_12_gram1_left_eq : splitChild? row8291Orientation.signs box8291_12_gram0_left 0 0 0 4 (81729521514790) false = box8291_12_gram1_left := by decide +kernel

private def box8291_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram0_left 0 0 0 4 (81729521514790) true).map Grid.toRows)
private def box8291_12_gram1_right : Option (Grid 12) := box8291_12_gram1_rightRows.map Grid.ofRows
private theorem box8291_12_gram1_right_eq : splitChild? row8291Orientation.signs box8291_12_gram0_left 0 0 0 4 (81729521514790) true = box8291_12_gram1_right := by decide +kernel

private def box8291_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240))).map Grid.toRows)
private def box8291_12_gram2_run0 : Option (Grid 12) := box8291_12_gram2_run0Rows.map Grid.ofRows
private theorem box8291_12_gram2_run0_eq : (box8291_12_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240)) = box8291_12_gram2_run0 := by decide +kernel

private theorem box8291_12_gram2_run : box8291_12_gram1_left.bind (run row8291Orientation.signs 3 0x904180413240) = box8291_12_gram2_run0 :=
  box8291_12_gram2_run0_eq

private def box8291_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram2_run0 0 0 0 6 (70861200318567) false).map Grid.toRows)
private def box8291_12_gram2_left : Option (Grid 12) := box8291_12_gram2_leftRows.map Grid.ofRows
private theorem box8291_12_gram2_left_eq : splitChild? row8291Orientation.signs box8291_12_gram2_run0 0 0 0 6 (70861200318567) false = box8291_12_gram2_left := by decide +kernel

private def box8291_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram2_run0 0 0 0 6 (70861200318567) true).map Grid.toRows)
private def box8291_12_gram2_right : Option (Grid 12) := box8291_12_gram2_rightRows.map Grid.ofRows
private theorem box8291_12_gram2_right_eq : splitChild? row8291Orientation.signs box8291_12_gram2_run0 0 0 0 6 (70861200318567) true = box8291_12_gram2_right := by decide +kernel

private def box8291_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram2_left.bind (run row8291Orientation.signs 10 0x64316310431060a880a640a6a096a08690646320))).map Grid.toRows)
private def box8291_12_gram3_run0 : Option (Grid 12) := box8291_12_gram3_run0Rows.map Grid.ofRows
private theorem box8291_12_gram3_run0_eq : (box8291_12_gram2_left.bind (run row8291Orientation.signs 10 0x64316310431060a880a640a6a096a08690646320)) = box8291_12_gram3_run0 := by decide +kernel

private theorem box8291_12_gram3_run : box8291_12_gram2_left.bind (run row8291Orientation.signs 10 0x64316310431060a880a640a6a096a08690646320) = box8291_12_gram3_run0 :=
  box8291_12_gram3_run0_eq

def box8291_12_gram3 : Tree 12 := .close 10 0x64316310431060a880a640a6a096a08690646320
private theorem box8291_12_gram3_checked : box8291_12_gram3.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram3_run (by decide +kernel)

private def box8291_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062))).map Grid.toRows)
private def box8291_12_gram4_run0 : Option (Grid 12) := box8291_12_gram4_run0Rows.map Grid.ofRows
private theorem box8291_12_gram4_run0_eq : (box8291_12_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062)) = box8291_12_gram4_run0 := by decide +kernel

private theorem box8291_12_gram4_run : box8291_12_gram2_right.bind (run row8291Orientation.signs 3 0x908480a68062) = box8291_12_gram4_run0 :=
  box8291_12_gram4_run0_eq

private def box8291_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram4_run0 0 0 0 4 (54158841499624) false).map Grid.toRows)
private def box8291_12_gram4_left : Option (Grid 12) := box8291_12_gram4_leftRows.map Grid.ofRows
private theorem box8291_12_gram4_left_eq : splitChild? row8291Orientation.signs box8291_12_gram4_run0 0 0 0 4 (54158841499624) false = box8291_12_gram4_left := by decide +kernel

private def box8291_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram4_run0 0 0 0 4 (54158841499624) true).map Grid.toRows)
private def box8291_12_gram4_right : Option (Grid 12) := box8291_12_gram4_rightRows.map Grid.ofRows
private theorem box8291_12_gram4_right_eq : splitChild? row8291Orientation.signs box8291_12_gram4_run0 0 0 0 4 (54158841499624) true = box8291_12_gram4_right := by decide +kernel

private def box8291_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram4_left.bind (run row8291Orientation.signs 32 0x741074b840766074876470647031746071607640713074b8607470647083831087a976a983a0a740a320769883a680a6709690a4a064a3617031a3206320a0848064714380413240))).map Grid.toRows)
private def box8291_12_gram5_run0 : Option (Grid 12) := box8291_12_gram5_run0Rows.map Grid.ofRows
private theorem box8291_12_gram5_run0_eq : (box8291_12_gram4_left.bind (run row8291Orientation.signs 32 0x741074b840766074876470647031746071607640713074b8607470647083831087a976a983a0a740a320769883a680a6709690a4a064a3617031a3206320a0848064714380413240)) = box8291_12_gram5_run0 := by decide +kernel

private def box8291_12_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram5_run0.bind (run row8291Orientation.signs 4 0x741074b840766074))).map Grid.toRows)
private def box8291_12_gram5_run32 : Option (Grid 12) := box8291_12_gram5_run32Rows.map Grid.ofRows
private theorem box8291_12_gram5_run32_eq : (box8291_12_gram5_run0.bind (run row8291Orientation.signs 4 0x741074b840766074)) = box8291_12_gram5_run32 := by decide +kernel

private theorem box8291_12_gram5_run : box8291_12_gram4_left.bind (run row8291Orientation.signs 36 0x741074b840766074876470647031746071607640713074b8607470647083831087a976a983a0a740a320769883a680a6709690a4a064a3617031a3206320a0848064714380413240) = box8291_12_gram5_run32 :=
  run_from_eq row8291Orientation.signs 32 4 0x741074b840766074876470647031746071607640713074b8607470647083831087a976a983a0a740a320769883a680a6709690a4a064a3617031a3206320a0848064714380413240 box8291_12_gram5_run0_eq (box8291_12_gram5_run32_eq)

def box8291_12_gram5 : Tree 12 := .close 36 0x741074b840766074876470647031746071607640713074b8607470647083831087a976a983a0a740a320769883a680a6709690a4a064a3617031a3206320a0848064714380413240
private theorem box8291_12_gram5_checked : box8291_12_gram5.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram5_run (by decide +kernel)

private def box8291_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram4_right.bind (run row8291Orientation.signs 32 0xb2a5ba83b243a360834063a8a098b487b38783a680969084a36483403240631087a9809642a5908460848064a780a0988096a286a3849064834082969084608492612140809642a590848096a28690848296809690747043904292616341804121404310))).map Grid.toRows)
private def box8291_12_gram6_run0 : Option (Grid 12) := box8291_12_gram6_run0Rows.map Grid.ofRows
private theorem box8291_12_gram6_run0_eq : (box8291_12_gram4_right.bind (run row8291Orientation.signs 32 0xb2a5ba83b243a360834063a8a098b487b38783a680969084a36483403240631087a9809642a5908460848064a780a0988096a286a3849064834082969084608492612140809642a590848096a28690848296809690747043904292616341804121404310)) = box8291_12_gram6_run0 := by decide +kernel

private def box8291_12_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram6_run0.bind (run row8291Orientation.signs 18 0xb2a5ba83b243a360834063a8a098b487b38783a680969084a36483403240631087a98096))).map Grid.toRows)
private def box8291_12_gram6_run32 : Option (Grid 12) := box8291_12_gram6_run32Rows.map Grid.ofRows
private theorem box8291_12_gram6_run32_eq : (box8291_12_gram6_run0.bind (run row8291Orientation.signs 18 0xb2a5ba83b243a360834063a8a098b487b38783a680969084a36483403240631087a98096)) = box8291_12_gram6_run32 := by decide +kernel

private theorem box8291_12_gram6_run : box8291_12_gram4_right.bind (run row8291Orientation.signs 50 0xb2a5ba83b243a360834063a8a098b487b38783a680969084a36483403240631087a9809642a5908460848064a780a0988096a286a3849064834082969084608492612140809642a590848096a28690848296809690747043904292616341804121404310) = box8291_12_gram6_run32 :=
  run_from_eq row8291Orientation.signs 32 18 0xb2a5ba83b243a360834063a8a098b487b38783a680969084a36483403240631087a9809642a5908460848064a780a0988096a286a3849064834082969084608492612140809642a590848096a28690848296809690747043904292616341804121404310 box8291_12_gram6_run0_eq (box8291_12_gram6_run32_eq)

def box8291_12_gram6 : Tree 12 := .close 50 0xb2a5ba83b243a360834063a8a098b487b38783a680969084a36483403240631087a9809642a5908460848064a780a0988096a286a3849064834082969084608492612140809642a590848096a28690848296809690747043904292616341804121404310
private theorem box8291_12_gram6_checked : box8291_12_gram6.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram6_run (by decide +kernel)

def box8291_12_gram4 : Tree 12 := .split 3 0x908480a68062 0 4 (54158841499624) box8291_12_gram5 box8291_12_gram6
private theorem box8291_12_gram4_checked : box8291_12_gram4.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box8291_12_gram4_run box8291_12_gram4_left_eq box8291_12_gram4_right_eq box8291_12_gram5_checked box8291_12_gram6_checked

def box8291_12_gram2 : Tree 12 := .split 3 0x904180413240 0 6 (70861200318567) box8291_12_gram3 box8291_12_gram4
private theorem box8291_12_gram2_checked : box8291_12_gram2.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram2_run box8291_12_gram2_left_eq box8291_12_gram2_right_eq box8291_12_gram3_checked box8291_12_gram4_checked

private def box8291_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram1_right.bind (run row8291Orientation.signs 32 0x8296a28642a59042926121408296a28642a582947143704392614031214043108296a28642a582949261214053208296a28642a582945042926140317290324021404310a28642a58296a28690a48294926140312140431042a5a28640314310829670439261403121404310403143106341703140314310a04140314310))).map Grid.toRows)
private def box8291_12_gram7_run0 : Option (Grid 12) := box8291_12_gram7_run0Rows.map Grid.ofRows
private theorem box8291_12_gram7_run0_eq : (box8291_12_gram1_right.bind (run row8291Orientation.signs 32 0x8296a28642a59042926121408296a28642a582947143704392614031214043108296a28642a582949261214053208296a28642a582945042926140317290324021404310a28642a58296a28690a48294926140312140431042a5a28640314310829670439261403121404310403143106341703140314310a04140314310)) = box8291_12_gram7_run0 := by decide +kernel

private def box8291_12_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram7_run0.bind (run row8291Orientation.signs 31 0x8296a28642a59042926121408296a28642a582947143704392614031214043108296a28642a582949261214053208296a28642a582945042926140317290))).map Grid.toRows)
private def box8291_12_gram7_run32 : Option (Grid 12) := box8291_12_gram7_run32Rows.map Grid.ofRows
private theorem box8291_12_gram7_run32_eq : (box8291_12_gram7_run0.bind (run row8291Orientation.signs 31 0x8296a28642a59042926121408296a28642a582947143704392614031214043108296a28642a582949261214053208296a28642a582945042926140317290)) = box8291_12_gram7_run32 := by decide +kernel

private theorem box8291_12_gram7_run : box8291_12_gram1_right.bind (run row8291Orientation.signs 63 0x8296a28642a59042926121408296a28642a582947143704392614031214043108296a28642a582949261214053208296a28642a582945042926140317290324021404310a28642a58296a28690a48294926140312140431042a5a28640314310829670439261403121404310403143106341703140314310a04140314310) = box8291_12_gram7_run32 :=
  run_from_eq row8291Orientation.signs 32 31 0x8296a28642a59042926121408296a28642a582947143704392614031214043108296a28642a582949261214053208296a28642a582945042926140317290324021404310a28642a58296a28690a48294926140312140431042a5a28640314310829670439261403121404310403143106341703140314310a04140314310 box8291_12_gram7_run0_eq (box8291_12_gram7_run32_eq)

private def box8291_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram7_run32 0 0 0 6 (75796462896986) false).map Grid.toRows)
private def box8291_12_gram7_left : Option (Grid 12) := box8291_12_gram7_leftRows.map Grid.ofRows
private theorem box8291_12_gram7_left_eq : splitChild? row8291Orientation.signs box8291_12_gram7_run32 0 0 0 6 (75796462896986) false = box8291_12_gram7_left := by decide +kernel

private def box8291_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram7_run32 0 0 0 6 (75796462896986) true).map Grid.toRows)
private def box8291_12_gram7_right : Option (Grid 12) := box8291_12_gram7_rightRows.map Grid.ofRows
private theorem box8291_12_gram7_right_eq : splitChild? row8291Orientation.signs box8291_12_gram7_run32 0 0 0 6 (75796462896986) true = box8291_12_gram7_right := by decide +kernel

private def box8291_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram7_left.bind (run row8291Orientation.signs 4 0x7064769076407610))).map Grid.toRows)
private def box8291_12_gram8_run0 : Option (Grid 12) := box8291_12_gram8_run0Rows.map Grid.ofRows
private theorem box8291_12_gram8_run0_eq : (box8291_12_gram7_left.bind (run row8291Orientation.signs 4 0x7064769076407610)) = box8291_12_gram8_run0 := by decide +kernel

private theorem box8291_12_gram8_run : box8291_12_gram7_left.bind (run row8291Orientation.signs 4 0x7064769076407610) = box8291_12_gram8_run0 :=
  box8291_12_gram8_run0_eq

def box8291_12_gram8 : Tree 12 := .close 4 0x7064769076407610
private theorem box8291_12_gram8_checked : box8291_12_gram8.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram8_run (by decide +kernel)

private def box8291_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram7_right.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a5926121408296a28642a554a2926121408296a28642a5926121408296a28642a5926140317260214043108296a28642a582949084704365a292618041403121404310))).map Grid.toRows)
private def box8291_12_gram9_run0 : Option (Grid 12) := box8291_12_gram9_run0Rows.map Grid.ofRows
private theorem box8291_12_gram9_run0_eq : (box8291_12_gram7_right.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a5926121408296a28642a554a2926121408296a28642a5926121408296a28642a5926140317260214043108296a28642a582949084704365a292618041403121404310)) = box8291_12_gram9_run0 := by decide +kernel

private def box8291_12_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram9_run0.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a59261))).map Grid.toRows)
private def box8291_12_gram9_run32 : Option (Grid 12) := box8291_12_gram9_run32Rows.map Grid.ofRows
private theorem box8291_12_gram9_run32_eq : (box8291_12_gram9_run0.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a59261)) = box8291_12_gram9_run32 := by decide +kernel

private def box8291_12_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram9_run32.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a2))).map Grid.toRows)
private def box8291_12_gram9_run64 : Option (Grid 12) := box8291_12_gram9_run64Rows.map Grid.ofRows
private theorem box8291_12_gram9_run64_eq : (box8291_12_gram9_run32.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a2)) = box8291_12_gram9_run64 := by decide +kernel

private def box8291_12_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram9_run64.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521))).map Grid.toRows)
private def box8291_12_gram9_run96 : Option (Grid 12) := box8291_12_gram9_run96Rows.map Grid.ofRows
private theorem box8291_12_gram9_run96_eq : (box8291_12_gram9_run64.bind (run row8291Orientation.signs 32 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521)) = box8291_12_gram9_run96 := by decide +kernel

private def box8291_12_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram9_run96.bind (run row8291Orientation.signs 4 0x95a865a885b785a6))).map Grid.toRows)
private def box8291_12_gram9_run128 : Option (Grid 12) := box8291_12_gram9_run128Rows.map Grid.ofRows
private theorem box8291_12_gram9_run128_eq : (box8291_12_gram9_run96.bind (run row8291Orientation.signs 4 0x95a865a885b785a6)) = box8291_12_gram9_run128 := by decide +kernel

private theorem box8291_12_gram9_run : box8291_12_gram7_right.bind (run row8291Orientation.signs 132 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a5926121408296a28642a554a2926121408296a28642a5926121408296a28642a5926140317260214043108296a28642a582949084704365a292618041403121404310) = box8291_12_gram9_run128 :=
  run_from_eq row8291Orientation.signs 32 100 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a5926121408296a28642a554a2926121408296a28642a5926121408296a28642a5926140317260214043108296a28642a582949084704365a292618041403121404310 box8291_12_gram9_run0_eq (run_from_eq row8291Orientation.signs 32 68 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a59261 box8291_12_gram9_run32_eq (run_from_eq row8291Orientation.signs 32 36 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a2 box8291_12_gram9_run64_eq (run_from_eq row8291Orientation.signs 32 4 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521 box8291_12_gram9_run96_eq (box8291_12_gram9_run128_eq))))

private def box8291_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram9_run128 0 0 0 6 (95465351024831) false).map Grid.toRows)
private def box8291_12_gram9_left : Option (Grid 12) := box8291_12_gram9_leftRows.map Grid.ofRows
private theorem box8291_12_gram9_left_eq : splitChild? row8291Orientation.signs box8291_12_gram9_run128 0 0 0 6 (95465351024831) false = box8291_12_gram9_left := by decide +kernel

private def box8291_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8291Orientation.signs box8291_12_gram9_run128 0 0 0 6 (95465351024831) true).map Grid.toRows)
private def box8291_12_gram9_right : Option (Grid 12) := box8291_12_gram9_rightRows.map Grid.ofRows
private theorem box8291_12_gram9_right_eq : splitChild? row8291Orientation.signs box8291_12_gram9_run128 0 0 0 6 (95465351024831) true = box8291_12_gram9_right := by decide +kernel

private def box8291_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram9_left.bind (run row8291Orientation.signs 12 0x915291425132926192513260516032406130213063206310))).map Grid.toRows)
private def box8291_12_gram10_run0 : Option (Grid 12) := box8291_12_gram10_run0Rows.map Grid.ofRows
private theorem box8291_12_gram10_run0_eq : (box8291_12_gram9_left.bind (run row8291Orientation.signs 12 0x915291425132926192513260516032406130213063206310)) = box8291_12_gram10_run0 := by decide +kernel

private theorem box8291_12_gram10_run : box8291_12_gram9_left.bind (run row8291Orientation.signs 12 0x915291425132926192513260516032406130213063206310) = box8291_12_gram10_run0 :=
  box8291_12_gram10_run0_eq

def box8291_12_gram10 : Tree 12 := .close 12 0x915291425132926192513260516032406130213063206310
private theorem box8291_12_gram10_checked : box8291_12_gram10.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box8291_12_gram10_run (by decide +kernel)

private def box8291_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8291_12_gram9_right.bind (run row8291Orientation.signs 1 0x6052))).map Grid.toRows)
private def box8291_12_gram11_run0 : Option (Grid 12) := box8291_12_gram11_run0Rows.map Grid.ofRows
private theorem box8291_12_gram11_run0_eq : (box8291_12_gram9_right.bind (run row8291Orientation.signs 1 0x6052)) = box8291_12_gram11_run0 := by decide +kernel

private theorem box8291_12_gram11_run : box8291_12_gram9_right.bind (run row8291Orientation.signs 1 0x6052) = box8291_12_gram11_run0 :=
  box8291_12_gram11_run0_eq

def box8291_12_gram11 : Tree 12 := .close 1 0x6052
private theorem box8291_12_gram11_checked : box8291_12_gram11.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box8291_12_gram11_run (by decide +kernel)

def box8291_12_gram9 : Tree 12 := .split 132 0x95a865a885b785a642a591a45374327450747254754354a251a250a25342a142652187903240214075b885b7539785a6a28672a542a5829454a251a2806275429342a14290429521652187903240214075b885b785a68296a28642a58294724354a251a280627542a14290429261652187903240214085a98296a28642a595a48294724354a251a28062a142904292619521324021408296a28642a5829451a25142926121408296a28642a554a2926121408296a28642a582949261754021408296a28642a5926121408296a28642a554a2926121408296a28642a5926121408296a28642a5926140317260214043108296a28642a582949084704365a292618041403121404310 0 6 (95465351024831) box8291_12_gram10 box8291_12_gram11
private theorem box8291_12_gram9_checked : box8291_12_gram9.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box8291_12_gram9_run box8291_12_gram9_left_eq box8291_12_gram9_right_eq box8291_12_gram10_checked box8291_12_gram11_checked

def box8291_12_gram7 : Tree 12 := .split 63 0x8296a28642a59042926121408296a28642a582947143704392614031214043108296a28642a582949261214053208296a28642a582945042926140317290324021404310a28642a58296a28690a48294926140312140431042a5a28640314310829670439261403121404310403143106341703140314310a04140314310 0 6 (75796462896986) box8291_12_gram8 box8291_12_gram9
private theorem box8291_12_gram7_checked : box8291_12_gram7.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box8291_12_gram7_run box8291_12_gram7_left_eq box8291_12_gram7_right_eq box8291_12_gram8_checked box8291_12_gram9_checked

def box8291_12_gram1 : Tree 12 := .split 0 0x0 0 4 (81729521514790) box8291_12_gram2 box8291_12_gram7
theorem box8291_12_gram1_checked : box8291_12_gram1.checkToFrom row8291Orientation.signs (fun _ => false) box8291_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box8291_12_gram1_run box8291_12_gram1_left_eq box8291_12_gram1_right_eq box8291_12_gram2_checked box8291_12_gram7_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
