module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27658Box07.Bounds

/-! # Gram checks for row 27658 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27658_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram135_left.bind (run row27658Orientation.signs 6 0x97539540b083547180715071))).map Grid.toRows)
private def box27658_7_gram136_run0 : Option (Grid 12) := box27658_7_gram136_run0Rows.map Grid.ofRows
private theorem box27658_7_gram136_run0_eq : (box27658_7_gram135_left.bind (run row27658Orientation.signs 6 0x97539540b083547180715071)) = box27658_7_gram136_run0 := by decide +kernel

private theorem box27658_7_gram136_run : box27658_7_gram135_left.bind (run row27658Orientation.signs 6 0x97539540b083547180715071) = box27658_7_gram136_run0 :=
  box27658_7_gram136_run0_eq

private def box27658_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram136_run0 0 0 0 7 (124693494971135) false).map Grid.toRows)
private def box27658_7_gram136_left : Option (Grid 12) := box27658_7_gram136_leftRows.map Grid.ofRows
private theorem box27658_7_gram136_left_eq : splitChild? row27658Orientation.signs box27658_7_gram136_run0 0 0 0 7 (124693494971135) false = box27658_7_gram136_left := by decide +kernel

private def box27658_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram136_run0 0 0 0 7 (124693494971135) true).map Grid.toRows)
private def box27658_7_gram136_right : Option (Grid 12) := box27658_7_gram136_rightRows.map Grid.ofRows
private theorem box27658_7_gram136_right_eq : splitChild? row27658Orientation.signs box27658_7_gram136_run0 0 0 0 7 (124693494971135) true = box27658_7_gram136_right := by decide +kernel

private def box27658_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram136_left.bind (run row27658Orientation.signs 9 0x954090535341403186727632437132707310))).map Grid.toRows)
private def box27658_7_gram137_run0 : Option (Grid 12) := box27658_7_gram137_run0Rows.map Grid.ofRows
private theorem box27658_7_gram137_run0_eq : (box27658_7_gram136_left.bind (run row27658Orientation.signs 9 0x954090535341403186727632437132707310)) = box27658_7_gram137_run0 := by decide +kernel

private theorem box27658_7_gram137_run : box27658_7_gram136_left.bind (run row27658Orientation.signs 9 0x954090535341403186727632437132707310) = box27658_7_gram137_run0 :=
  box27658_7_gram137_run0_eq

private def box27658_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram137_run0 0 0 1 7 (-84945490789442) false).map Grid.toRows)
private def box27658_7_gram137_left : Option (Grid 12) := box27658_7_gram137_leftRows.map Grid.ofRows
private theorem box27658_7_gram137_left_eq : splitChild? row27658Orientation.signs box27658_7_gram137_run0 0 0 1 7 (-84945490789442) false = box27658_7_gram137_left := by decide +kernel

private def box27658_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram137_run0 0 0 1 7 (-84945490789442) true).map Grid.toRows)
private def box27658_7_gram137_right : Option (Grid 12) := box27658_7_gram137_rightRows.map Grid.ofRows
private theorem box27658_7_gram137_right_eq : splitChild? row27658Orientation.signs box27658_7_gram137_run0 0 0 1 7 (-84945490789442) true = box27658_7_gram137_right := by decide +kernel

private def box27658_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram137_left.bind (run row27658Orientation.signs 32 0x8176617586b465a3b683b352a3526352867165ba86b964b9a3b9a397a9b6b5a6b6a5b2a5b6956175a265b593615398409740954065bab695b59398539053653264715031b290954065bab084b5935273925390535341504140319540b3846173905376328571847154714371507132707310))).map Grid.toRows)
private def box27658_7_gram138_run0 : Option (Grid 12) := box27658_7_gram138_run0Rows.map Grid.ofRows
private theorem box27658_7_gram138_run0_eq : (box27658_7_gram137_left.bind (run row27658Orientation.signs 32 0x8176617586b465a3b683b352a3526352867165ba86b964b9a3b9a397a9b6b5a6b6a5b2a5b6956175a265b593615398409740954065bab695b59398539053653264715031b290954065bab084b5935273925390535341504140319540b3846173905376328571847154714371507132707310)) = box27658_7_gram138_run0 := by decide +kernel

private def box27658_7_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram138_run0.bind (run row27658Orientation.signs 25 0x8176617586b465a3b683b352a3526352867165ba86b964b9a3b9a397a9b6b5a6b6a5b2a5b6956175a265b593615398409740))).map Grid.toRows)
private def box27658_7_gram138_run32 : Option (Grid 12) := box27658_7_gram138_run32Rows.map Grid.ofRows
private theorem box27658_7_gram138_run32_eq : (box27658_7_gram138_run0.bind (run row27658Orientation.signs 25 0x8176617586b465a3b683b352a3526352867165ba86b964b9a3b9a397a9b6b5a6b6a5b2a5b6956175a265b593615398409740)) = box27658_7_gram138_run32 := by decide +kernel

private theorem box27658_7_gram138_run : box27658_7_gram137_left.bind (run row27658Orientation.signs 57 0x8176617586b465a3b683b352a3526352867165ba86b964b9a3b9a397a9b6b5a6b6a5b2a5b6956175a265b593615398409740954065bab695b59398539053653264715031b290954065bab084b5935273925390535341504140319540b3846173905376328571847154714371507132707310) = box27658_7_gram138_run32 :=
  run_from_eq row27658Orientation.signs 32 25 0x8176617586b465a3b683b352a3526352867165ba86b964b9a3b9a397a9b6b5a6b6a5b2a5b6956175a265b593615398409740954065bab695b59398539053653264715031b290954065bab084b5935273925390535341504140319540b3846173905376328571847154714371507132707310 box27658_7_gram138_run0_eq (box27658_7_gram138_run32_eq)

def box27658_7_gram138 : Tree 12 := .close 57 0x8176617586b465a3b683b352a3526352867165ba86b964b9a3b9a397a9b6b5a6b6a5b2a5b6956175a265b593615398409740954065bab695b59398539053653264715031b290954065bab084b5935273925390535341504140319540b3846173905376328571847154714371507132707310
private theorem box27658_7_gram138_checked : box27658_7_gram138.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram138_run (by decide +kernel)

private def box27658_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram137_right.bind (run row27658Orientation.signs 17 0x9540b184b1939053954091409174534140319740b384425390538471547143715071))).map Grid.toRows)
private def box27658_7_gram139_run0 : Option (Grid 12) := box27658_7_gram139_run0Rows.map Grid.ofRows
private theorem box27658_7_gram139_run0_eq : (box27658_7_gram137_right.bind (run row27658Orientation.signs 17 0x9540b184b1939053954091409174534140319740b384425390538471547143715071)) = box27658_7_gram139_run0 := by decide +kernel

private theorem box27658_7_gram139_run : box27658_7_gram137_right.bind (run row27658Orientation.signs 17 0x9540b184b1939053954091409174534140319740b384425390538471547143715071) = box27658_7_gram139_run0 :=
  box27658_7_gram139_run0_eq

private def box27658_7_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram139_run0 0 0 0 7 (118940889776782) false).map Grid.toRows)
private def box27658_7_gram139_left : Option (Grid 12) := box27658_7_gram139_leftRows.map Grid.ofRows
private theorem box27658_7_gram139_left_eq : splitChild? row27658Orientation.signs box27658_7_gram139_run0 0 0 0 7 (118940889776782) false = box27658_7_gram139_left := by decide +kernel

private def box27658_7_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram139_run0 0 0 0 7 (118940889776782) true).map Grid.toRows)
private def box27658_7_gram139_right : Option (Grid 12) := box27658_7_gram139_rightRows.map Grid.ofRows
private theorem box27658_7_gram139_right_eq : splitChild? row27658Orientation.signs box27658_7_gram139_run0 0 0 0 7 (118940889776782) true = box27658_7_gram139_right := by decide +kernel

private def box27658_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram139_left.bind (run row27658Orientation.signs 4 0x5341437142707310))).map Grid.toRows)
private def box27658_7_gram140_run0 : Option (Grid 12) := box27658_7_gram140_run0Rows.map Grid.ofRows
private theorem box27658_7_gram140_run0_eq : (box27658_7_gram139_left.bind (run row27658Orientation.signs 4 0x5341437142707310)) = box27658_7_gram140_run0 := by decide +kernel

private theorem box27658_7_gram140_run : box27658_7_gram139_left.bind (run row27658Orientation.signs 4 0x5341437142707310) = box27658_7_gram140_run0 :=
  box27658_7_gram140_run0_eq

private def box27658_7_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram140_run0 0 0 1 7 (-82045541275048) false).map Grid.toRows)
private def box27658_7_gram140_left : Option (Grid 12) := box27658_7_gram140_leftRows.map Grid.ofRows
private theorem box27658_7_gram140_left_eq : splitChild? row27658Orientation.signs box27658_7_gram140_run0 0 0 1 7 (-82045541275048) false = box27658_7_gram140_left := by decide +kernel

private def box27658_7_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27658Orientation.signs box27658_7_gram140_run0 0 0 1 7 (-82045541275048) true).map Grid.toRows)
private def box27658_7_gram140_right : Option (Grid 12) := box27658_7_gram140_rightRows.map Grid.ofRows
private theorem box27658_7_gram140_right_eq : splitChild? row27658Orientation.signs box27658_7_gram140_run0 0 0 1 7 (-82045541275048) true = box27658_7_gram140_right := by decide +kernel

private def box27658_7_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram140_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175867165ba86b96197b6a5b6959174b59365326132534198709840b74097409540b384b184b084217450745273617390537632857184715471437150714071327021707310))).map Grid.toRows)
private def box27658_7_gram141_run0 : Option (Grid 12) := box27658_7_gram141_run0Rows.map Grid.ofRows
private theorem box27658_7_gram141_run0_eq : (box27658_7_gram140_left.bind (run row27658Orientation.signs 32 0xb186b176b6a586756175867165ba86b96197b6a5b6959174b59365326132534198709840b74097409540b384b184b084217450745273617390537632857184715471437150714071327021707310)) = box27658_7_gram141_run0 := by decide +kernel

private def box27658_7_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram141_run0.bind (run row27658Orientation.signs 7 0xb186b176b6a586756175867165ba))).map Grid.toRows)
private def box27658_7_gram141_run32 : Option (Grid 12) := box27658_7_gram141_run32Rows.map Grid.ofRows
private theorem box27658_7_gram141_run32_eq : (box27658_7_gram141_run0.bind (run row27658Orientation.signs 7 0xb186b176b6a586756175867165ba)) = box27658_7_gram141_run32 := by decide +kernel

private theorem box27658_7_gram141_run : box27658_7_gram140_left.bind (run row27658Orientation.signs 39 0xb186b176b6a586756175867165ba86b96197b6a5b6959174b59365326132534198709840b74097409540b384b184b084217450745273617390537632857184715471437150714071327021707310) = box27658_7_gram141_run32 :=
  run_from_eq row27658Orientation.signs 32 7 0xb186b176b6a586756175867165ba86b96197b6a5b6959174b59365326132534198709840b74097409540b384b184b084217450745273617390537632857184715471437150714071327021707310 box27658_7_gram141_run0_eq (box27658_7_gram141_run32_eq)

def box27658_7_gram141 : Tree 12 := .close 39 0xb186b176b6a586756175867165ba86b96197b6a5b6959174b59365326132534198709840b74097409540b384b184b084217450745273617390537632857184715471437150714071327021707310
private theorem box27658_7_gram141_checked : box27658_7_gram141.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram140_left = true :=
  Tree.checkToFrom_close_eq box27658_7_gram141_run (by decide +kernel)

private def box27658_7_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram140_right.bind (run row27658Orientation.signs 29 0x965395626352954065bab593b673925390535271507153412170b74095402130b384b08450748073905376328471547143715071407132707310))).map Grid.toRows)
private def box27658_7_gram142_run0 : Option (Grid 12) := box27658_7_gram142_run0Rows.map Grid.ofRows
private theorem box27658_7_gram142_run0_eq : (box27658_7_gram140_right.bind (run row27658Orientation.signs 29 0x965395626352954065bab593b673925390535271507153412170b74095402130b384b08450748073905376328471547143715071407132707310)) = box27658_7_gram142_run0 := by decide +kernel

private theorem box27658_7_gram142_run : box27658_7_gram140_right.bind (run row27658Orientation.signs 29 0x965395626352954065bab593b673925390535271507153412170b74095402130b384b08450748073905376328471547143715071407132707310) = box27658_7_gram142_run0 :=
  box27658_7_gram142_run0_eq

def box27658_7_gram142 : Tree 12 := .close 29 0x965395626352954065bab593b673925390535271507153412170b74095402130b384b08450748073905376328471547143715071407132707310
private theorem box27658_7_gram142_checked : box27658_7_gram142.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram140_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram142_run (by decide +kernel)

def box27658_7_gram140 : Tree 12 := .split 4 0x5341437142707310 1 7 (-82045541275048) box27658_7_gram141 box27658_7_gram142
private theorem box27658_7_gram140_checked : box27658_7_gram140.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram139_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram140_run box27658_7_gram140_left_eq box27658_7_gram140_right_eq box27658_7_gram141_checked box27658_7_gram142_checked

private def box27658_7_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram139_right.bind (run row27658Orientation.signs 32 0x926565a3a3b2b352a3526352b28192709740954065baa3b9a397a9b6b176b6a5b2a5b6956175a265b593905365325031b7909740954065bab695b084b593b2835273905365325341403182709540b38452736173217390537632437182718071507132707310))).map Grid.toRows)
private def box27658_7_gram143_run0 : Option (Grid 12) := box27658_7_gram143_run0Rows.map Grid.ofRows
private theorem box27658_7_gram143_run0_eq : (box27658_7_gram139_right.bind (run row27658Orientation.signs 32 0x926565a3a3b2b352a3526352b28192709740954065baa3b9a397a9b6b176b6a5b2a5b6956175a265b593905365325031b7909740954065bab695b084b593b2835273905365325341403182709540b38452736173217390537632437182718071507132707310)) = box27658_7_gram143_run0 := by decide +kernel

private def box27658_7_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram143_run0.bind (run row27658Orientation.signs 19 0x926565a3a3b2b352a3526352b28192709740954065baa3b9a397a9b6b176b6a5b2a5b6956175))).map Grid.toRows)
private def box27658_7_gram143_run32 : Option (Grid 12) := box27658_7_gram143_run32Rows.map Grid.ofRows
private theorem box27658_7_gram143_run32_eq : (box27658_7_gram143_run0.bind (run row27658Orientation.signs 19 0x926565a3a3b2b352a3526352b28192709740954065baa3b9a397a9b6b176b6a5b2a5b6956175)) = box27658_7_gram143_run32 := by decide +kernel

private theorem box27658_7_gram143_run : box27658_7_gram139_right.bind (run row27658Orientation.signs 51 0x926565a3a3b2b352a3526352b28192709740954065baa3b9a397a9b6b176b6a5b2a5b6956175a265b593905365325031b7909740954065bab695b084b593b2835273905365325341403182709540b38452736173217390537632437182718071507132707310) = box27658_7_gram143_run32 :=
  run_from_eq row27658Orientation.signs 32 19 0x926565a3a3b2b352a3526352b28192709740954065baa3b9a397a9b6b176b6a5b2a5b6956175a265b593905365325031b7909740954065bab695b084b593b2835273905365325341403182709540b38452736173217390537632437182718071507132707310 box27658_7_gram143_run0_eq (box27658_7_gram143_run32_eq)

def box27658_7_gram143 : Tree 12 := .close 51 0x926565a3a3b2b352a3526352b28192709740954065baa3b9a397a9b6b176b6a5b2a5b6956175a265b593905365325031b7909740954065bab695b084b593b2835273905365325341403182709540b38452736173217390537632437182718071507132707310
private theorem box27658_7_gram143_checked : box27658_7_gram143.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram139_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram143_run (by decide +kernel)

def box27658_7_gram139 : Tree 12 := .split 17 0x9540b184b1939053954091409174534140319740b384425390538471547143715071 0 7 (118940889776782) box27658_7_gram140 box27658_7_gram143
private theorem box27658_7_gram139_checked : box27658_7_gram139.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram137_right = true :=
  Tree.checkToFrom_split_eq box27658_7_gram139_run box27658_7_gram139_left_eq box27658_7_gram139_right_eq box27658_7_gram140_checked box27658_7_gram143_checked

def box27658_7_gram137 : Tree 12 := .split 9 0x954090535341403186727632437132707310 1 7 (-84945490789442) box27658_7_gram138 box27658_7_gram139
private theorem box27658_7_gram137_checked : box27658_7_gram137.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram137_run box27658_7_gram137_left_eq box27658_7_gram137_right_eq box27658_7_gram138_checked box27658_7_gram139_checked

private def box27658_7_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27658_7_gram136_right.bind (run row27658Orientation.signs 20 0x65bab593b683657386328671534182709540b3848673617380739053763243715071407132707310))).map Grid.toRows)
private def box27658_7_gram144_run0 : Option (Grid 12) := box27658_7_gram144_run0Rows.map Grid.ofRows
private theorem box27658_7_gram144_run0_eq : (box27658_7_gram136_right.bind (run row27658Orientation.signs 20 0x65bab593b683657386328671534182709540b3848673617380739053763243715071407132707310)) = box27658_7_gram144_run0 := by decide +kernel

private theorem box27658_7_gram144_run : box27658_7_gram136_right.bind (run row27658Orientation.signs 20 0x65bab593b683657386328671534182709540b3848673617380739053763243715071407132707310) = box27658_7_gram144_run0 :=
  box27658_7_gram144_run0_eq

def box27658_7_gram144 : Tree 12 := .close 20 0x65bab593b683657386328671534182709540b3848673617380739053763243715071407132707310
private theorem box27658_7_gram144_checked : box27658_7_gram144.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram136_right = true :=
  Tree.checkToFrom_close_eq box27658_7_gram144_run (by decide +kernel)

def box27658_7_gram136 : Tree 12 := .split 6 0x97539540b083547180715071 0 7 (124693494971135) box27658_7_gram137 box27658_7_gram144
theorem box27658_7_gram136_checked : box27658_7_gram136.checkToFrom row27658Orientation.signs (fun _ => false) box27658_7_gram135_left = true :=
  Tree.checkToFrom_split_eq box27658_7_gram136_run box27658_7_gram136_left_eq box27658_7_gram136_right_eq box27658_7_gram137_checked box27658_7_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
