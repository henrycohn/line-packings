module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram299_left.bind (run row30328Orientation.signs 2 0xa8b5ba75))).map Grid.toRows)
private def box30328_28_gram300_run0 : Option (Grid 12) := box30328_28_gram300_run0Rows.map Grid.ofRows
private theorem box30328_28_gram300_run0_eq : (box30328_28_gram299_left.bind (run row30328Orientation.signs 2 0xa8b5ba75)) = box30328_28_gram300_run0 := by decide +kernel

private theorem box30328_28_gram300_run : box30328_28_gram299_left.bind (run row30328Orientation.signs 2 0xa8b5ba75) = box30328_28_gram300_run0 :=
  box30328_28_gram300_run0_eq

private def box30328_28_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram300_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram300_left : Option (Grid 12) := box30328_28_gram300_leftRows.map Grid.ofRows
private theorem box30328_28_gram300_left_eq : splitChild? row30328Orientation.signs box30328_28_gram300_run0 0 0 0 5 (130234429369519) false = box30328_28_gram300_left := by decide +kernel

private def box30328_28_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram300_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram300_right : Option (Grid 12) := box30328_28_gram300_rightRows.map Grid.ofRows
private theorem box30328_28_gram300_right_eq : splitChild? row30328Orientation.signs box30328_28_gram300_run0 0 0 0 5 (130234429369519) true = box30328_28_gram300_right := by decide +kernel

private def box30328_28_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram300_left.bind (run row30328Orientation.signs 5 0xa051a172725071502150))).map Grid.toRows)
private def box30328_28_gram301_run0 : Option (Grid 12) := box30328_28_gram301_run0Rows.map Grid.ofRows
private theorem box30328_28_gram301_run0_eq : (box30328_28_gram300_left.bind (run row30328Orientation.signs 5 0xa051a172725071502150)) = box30328_28_gram301_run0 := by decide +kernel

private theorem box30328_28_gram301_run : box30328_28_gram300_left.bind (run row30328Orientation.signs 5 0xa051a172725071502150) = box30328_28_gram301_run0 :=
  box30328_28_gram301_run0_eq

private def box30328_28_gram301_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram301_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram301_left : Option (Grid 12) := box30328_28_gram301_leftRows.map Grid.ofRows
private theorem box30328_28_gram301_left_eq : splitChild? row30328Orientation.signs box30328_28_gram301_run0 0 0 0 7 (107688636678228) false = box30328_28_gram301_left := by decide +kernel

private def box30328_28_gram301_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram301_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram301_right : Option (Grid 12) := box30328_28_gram301_rightRows.map Grid.ofRows
private theorem box30328_28_gram301_right_eq : splitChild? row30328Orientation.signs box30328_28_gram301_run0 0 0 0 7 (107688636678228) true = box30328_28_gram301_right := by decide +kernel

private def box30328_28_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram301_left.bind (run row30328Orientation.signs 18 0xb052b210b073a051b3a0b073a172b052b271a051b3a771a5a372a172a072327072507150))).map Grid.toRows)
private def box30328_28_gram302_run0 : Option (Grid 12) := box30328_28_gram302_run0Rows.map Grid.ofRows
private theorem box30328_28_gram302_run0_eq : (box30328_28_gram301_left.bind (run row30328Orientation.signs 18 0xb052b210b073a051b3a0b073a172b052b271a051b3a771a5a372a172a072327072507150)) = box30328_28_gram302_run0 := by decide +kernel

private theorem box30328_28_gram302_run : box30328_28_gram301_left.bind (run row30328Orientation.signs 18 0xb052b210b073a051b3a0b073a172b052b271a051b3a771a5a372a172a072327072507150) = box30328_28_gram302_run0 :=
  box30328_28_gram302_run0_eq

private def box30328_28_gram302_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram302_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram302_left : Option (Grid 12) := box30328_28_gram302_leftRows.map Grid.ofRows
private theorem box30328_28_gram302_left_eq : splitChild? row30328Orientation.signs box30328_28_gram302_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram302_left := by decide +kernel

private def box30328_28_gram302_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram302_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram302_right : Option (Grid 12) := box30328_28_gram302_rightRows.map Grid.ofRows
private theorem box30328_28_gram302_right_eq : splitChild? row30328Orientation.signs box30328_28_gram302_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram302_right := by decide +kernel

private def box30328_28_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram302_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram303_run0 : Option (Grid 12) := box30328_28_gram303_run0Rows.map Grid.ofRows
private theorem box30328_28_gram303_run0_eq : (box30328_28_gram302_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram303_run0 := by decide +kernel

private theorem box30328_28_gram303_run : box30328_28_gram302_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram303_run0 :=
  box30328_28_gram303_run0_eq

def box30328_28_gram303 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram303_checked : box30328_28_gram303.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram302_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram303_run (by decide +kernel)

private def box30328_28_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram302_right.bind (run row30328Orientation.signs 8 0x71a5b07374b1b3a0a150a0b571a5ba75))).map Grid.toRows)
private def box30328_28_gram304_run0 : Option (Grid 12) := box30328_28_gram304_run0Rows.map Grid.ofRows
private theorem box30328_28_gram304_run0_eq : (box30328_28_gram302_right.bind (run row30328Orientation.signs 8 0x71a5b07374b1b3a0a150a0b571a5ba75)) = box30328_28_gram304_run0 := by decide +kernel

private theorem box30328_28_gram304_run : box30328_28_gram302_right.bind (run row30328Orientation.signs 8 0x71a5b07374b1b3a0a150a0b571a5ba75) = box30328_28_gram304_run0 :=
  box30328_28_gram304_run0_eq

private def box30328_28_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram304_run0 0 0 0 5 (124597981196696) false).map Grid.toRows)
private def box30328_28_gram304_left : Option (Grid 12) := box30328_28_gram304_leftRows.map Grid.ofRows
private theorem box30328_28_gram304_left_eq : splitChild? row30328Orientation.signs box30328_28_gram304_run0 0 0 0 5 (124597981196696) false = box30328_28_gram304_left := by decide +kernel

private def box30328_28_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram304_run0 0 0 0 5 (124597981196696) true).map Grid.toRows)
private def box30328_28_gram304_right : Option (Grid 12) := box30328_28_gram304_rightRows.map Grid.ofRows
private theorem box30328_28_gram304_right_eq : splitChild? row30328Orientation.signs box30328_28_gram304_run0 0 0 0 5 (124597981196696) true = box30328_28_gram304_right := by decide +kernel

private def box30328_28_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram304_left.bind (run row30328Orientation.signs 25 0x63b886a082308073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0524251a051b2502150))).map Grid.toRows)
private def box30328_28_gram305_run0 : Option (Grid 12) := box30328_28_gram305_run0Rows.map Grid.ofRows
private theorem box30328_28_gram305_run0_eq : (box30328_28_gram304_left.bind (run row30328Orientation.signs 25 0x63b886a082308073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0524251a051b2502150)) = box30328_28_gram305_run0 := by decide +kernel

private theorem box30328_28_gram305_run : box30328_28_gram304_left.bind (run row30328Orientation.signs 25 0x63b886a082308073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0524251a051b2502150) = box30328_28_gram305_run0 :=
  box30328_28_gram305_run0_eq

private def box30328_28_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram305_run0 0 0 0 7 (102052188505405) false).map Grid.toRows)
private def box30328_28_gram305_left : Option (Grid 12) := box30328_28_gram305_leftRows.map Grid.ofRows
private theorem box30328_28_gram305_left_eq : splitChild? row30328Orientation.signs box30328_28_gram305_run0 0 0 0 7 (102052188505405) false = box30328_28_gram305_left := by decide +kernel

private def box30328_28_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram305_run0 0 0 0 7 (102052188505405) true).map Grid.toRows)
private def box30328_28_gram305_right : Option (Grid 12) := box30328_28_gram305_rightRows.map Grid.ofRows
private theorem box30328_28_gram305_right_eq : splitChild? row30328Orientation.signs box30328_28_gram305_run0 0 0 0 7 (102052188505405) true = box30328_28_gram305_right := by decide +kernel

private def box30328_28_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram305_left.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a43242714031741063b843b882b66583a8538653a2538253a372637265b086a071305320b4103210b073a8536572a3726172a072607242314031b370317071207210))).map Grid.toRows)
private def box30328_28_gram306_run0 : Option (Grid 12) := box30328_28_gram306_run0Rows.map Grid.ofRows
private theorem box30328_28_gram306_run0_eq : (box30328_28_gram305_left.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a43242714031741063b843b882b66583a8538653a2538253a372637265b086a071305320b4103210b073a8536572a3726172a072607242314031b370317071207210)) = box30328_28_gram306_run0 := by decide +kernel

private def box30328_28_gram306_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram306_run0.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a432))).map Grid.toRows)
private def box30328_28_gram306_run32 : Option (Grid 12) := box30328_28_gram306_run32Rows.map Grid.ofRows
private theorem box30328_28_gram306_run32_eq : (box30328_28_gram306_run0.bind (run row30328Orientation.signs 32 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a432)) = box30328_28_gram306_run32 := by decide +kernel

private def box30328_28_gram306_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram306_run32.bind (run row30328Orientation.signs 6 0x20a5a28442a34263a853a253))).map Grid.toRows)
private def box30328_28_gram306_run64 : Option (Grid 12) := box30328_28_gram306_run64Rows.map Grid.ofRows
private theorem box30328_28_gram306_run64_eq : (box30328_28_gram306_run32.bind (run row30328Orientation.signs 6 0x20a5a28442a34263a853a253)) = box30328_28_gram306_run64 := by decide +kernel

private theorem box30328_28_gram306_run : box30328_28_gram305_left.bind (run row30328Orientation.signs 70 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a43242714031741063b843b882b66583a8538653a2538253a372637265b086a071305320b4103210b073a8536572a3726172a072607242314031b370317071207210) = box30328_28_gram306_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a43242714031741063b843b882b66583a8538653a2538253a372637265b086a071305320b4103210b073a8536572a3726172a072607242314031b370317071207210 box30328_28_gram306_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a432 box30328_28_gram306_run32_eq (box30328_28_gram306_run64_eq))

def box30328_28_gram306 : Tree 12 := .close 70 0x20a5a28442a34263a853a253a05343a2a48253824382a3726372a832763285326432427164317480637064a963b8827674838073607372638653a253a3728762805260528732a6326532a43242714031741063b843b882b66583a8538653a2538253a372637265b086a071305320b4103210b073a8536572a3726172a072607242314031b370317071207210
private theorem box30328_28_gram306_checked : box30328_28_gram306.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram305_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram306_run (by decide +kernel)

private def box30328_28_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram305_right.bind (run row30328Orientation.signs 29 0x856086508520652080b68276807360738762605287328632763263b882b6658386538253637265b086a053203210b07360723170725071507230))).map Grid.toRows)
private def box30328_28_gram307_run0 : Option (Grid 12) := box30328_28_gram307_run0Rows.map Grid.ofRows
private theorem box30328_28_gram307_run0_eq : (box30328_28_gram305_right.bind (run row30328Orientation.signs 29 0x856086508520652080b68276807360738762605287328632763263b882b6658386538253637265b086a053203210b07360723170725071507230)) = box30328_28_gram307_run0 := by decide +kernel

private theorem box30328_28_gram307_run : box30328_28_gram305_right.bind (run row30328Orientation.signs 29 0x856086508520652080b68276807360738762605287328632763263b882b6658386538253637265b086a053203210b07360723170725071507230) = box30328_28_gram307_run0 :=
  box30328_28_gram307_run0_eq

def box30328_28_gram307 : Tree 12 := .close 29 0x856086508520652080b68276807360738762605287328632763263b882b6658386538253637265b086a053203210b07360723170725071507230
private theorem box30328_28_gram307_checked : box30328_28_gram307.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram305_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram307_run (by decide +kernel)

def box30328_28_gram305 : Tree 12 := .split 25 0x63b886a082308073a8538753a672a3726072321043b853b731b772b571a5b370b250a1503120a0b5b0524251a051b2502150 0 7 (102052188505405) box30328_28_gram306 box30328_28_gram307
private theorem box30328_28_gram305_checked : box30328_28_gram305.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram304_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram305_run box30328_28_gram305_left_eq box30328_28_gram305_right_eq box30328_28_gram306_checked box30328_28_gram307_checked

private def box30328_28_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram304_right.bind (run row30328Orientation.signs 22 0x63b886a08073a853875343b853b7a372b370b250312031b7a0b5b0a5a67260724251a0513270725071502150))).map Grid.toRows)
private def box30328_28_gram308_run0 : Option (Grid 12) := box30328_28_gram308_run0Rows.map Grid.ofRows
private theorem box30328_28_gram308_run0_eq : (box30328_28_gram304_right.bind (run row30328Orientation.signs 22 0x63b886a08073a853875343b853b7a372b370b250312031b7a0b5b0a5a67260724251a0513270725071502150)) = box30328_28_gram308_run0 := by decide +kernel

private theorem box30328_28_gram308_run : box30328_28_gram304_right.bind (run row30328Orientation.signs 22 0x63b886a08073a853875343b853b7a372b370b250312031b7a0b5b0a5a67260724251a0513270725071502150) = box30328_28_gram308_run0 :=
  box30328_28_gram308_run0_eq

private def box30328_28_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram308_run0 0 0 0 7 (102052188505405) false).map Grid.toRows)
private def box30328_28_gram308_left : Option (Grid 12) := box30328_28_gram308_leftRows.map Grid.ofRows
private theorem box30328_28_gram308_left_eq : splitChild? row30328Orientation.signs box30328_28_gram308_run0 0 0 0 7 (102052188505405) false = box30328_28_gram308_left := by decide +kernel

private def box30328_28_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram308_run0 0 0 0 7 (102052188505405) true).map Grid.toRows)
private def box30328_28_gram308_right : Option (Grid 12) := box30328_28_gram308_rightRows.map Grid.ofRows
private theorem box30328_28_gram308_right_eq : splitChild? row30328Orientation.signs box30328_28_gram308_run0 0 0 0 7 (102052188505405) true = box30328_28_gram308_right := by decide +kernel

private def box30328_28_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram308_left.bind (run row30328Orientation.signs 32 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732403163b843b882b66583a8538653a2538253a372637265b086a065a082307130b4105310321053b78073a85387536572a37260724031b3705370327031707250))).map Grid.toRows)
private def box30328_28_gram309_run0 : Option (Grid 12) := box30328_28_gram309_run0Rows.map Grid.ofRows
private theorem box30328_28_gram309_run0_eq : (box30328_28_gram308_left.bind (run row30328Orientation.signs 32 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732403163b843b882b66583a8538653a2538253a372637265b086a065a082307130b4105310321053b78073a85387536572a37260724031b3705370327031707250)) = box30328_28_gram309_run0 := by decide +kernel

private def box30328_28_gram309_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram309_run0.bind (run row30328Orientation.signs 32 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732))).map Grid.toRows)
private def box30328_28_gram309_run32 : Option (Grid 12) := box30328_28_gram309_run32Rows.map Grid.ofRows
private theorem box30328_28_gram309_run32_eq : (box30328_28_gram309_run0.bind (run row30328Orientation.signs 32 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732)) = box30328_28_gram309_run32 := by decide +kernel

private def box30328_28_gram309_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram309_run32.bind (run row30328Orientation.signs 9 0x6431637031706150315076307120612064a9))).map Grid.toRows)
private def box30328_28_gram309_run64 : Option (Grid 12) := box30328_28_gram309_run64Rows.map Grid.ofRows
private theorem box30328_28_gram309_run64_eq : (box30328_28_gram309_run32.bind (run row30328Orientation.signs 9 0x6431637031706150315076307120612064a9)) = box30328_28_gram309_run64 := by decide +kernel

private theorem box30328_28_gram309_run : box30328_28_gram308_left.bind (run row30328Orientation.signs 73 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732403163b843b882b66583a8538653a2538253a372637265b086a065a082307130b4105310321053b78073a85387536572a37260724031b3705370327031707250) = box30328_28_gram309_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732403163b843b882b66583a8538653a2538253a372637265b086a065a082307130b4105310321053b78073a85387536572a37260724031b3705370327031707250 box30328_28_gram309_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732 box30328_28_gram309_run32_eq (box30328_28_gram309_run64_eq))

def box30328_28_gram309 : Tree 12 := .close 73 0x6431637031706150315076307120612064a96587728663858765658360738653825343a2a48253824382a8328732a6328532653242717480637063b88276748380736073a2538672a3728762805260528732403163b843b882b66583a8538653a2538253a372637265b086a065a082307130b4105310321053b78073a85387536572a37260724031b3705370327031707250
private theorem box30328_28_gram309_checked : box30328_28_gram309.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram308_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram309_run (by decide +kernel)

private def box30328_28_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram308_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658385638653637276326532321063b886536572637265b06570537032703170725071507230))).map Grid.toRows)
private def box30328_28_gram310_run0 : Option (Grid 12) := box30328_28_gram310_run0Rows.map Grid.ofRows
private theorem box30328_28_gram310_run0_eq : (box30328_28_gram308_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658385638653637276326532321063b886536572637265b06570537032703170725071507230)) = box30328_28_gram310_run0 := by decide +kernel

private theorem box30328_28_gram310_run : box30328_28_gram308_right.bind (run row30328Orientation.signs 24 0x327676b572b56385b265658385638653637276326532321063b886536572637265b06570537032703170725071507230) = box30328_28_gram310_run0 :=
  box30328_28_gram310_run0_eq

def box30328_28_gram310 : Tree 12 := .close 24 0x327676b572b56385b265658385638653637276326532321063b886536572637265b06570537032703170725071507230
private theorem box30328_28_gram310_checked : box30328_28_gram310.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram308_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram310_run (by decide +kernel)

def box30328_28_gram308 : Tree 12 := .split 22 0x63b886a08073a853875343b853b7a372b370b250312031b7a0b5b0a5a67260724251a0513270725071502150 0 7 (102052188505405) box30328_28_gram309 box30328_28_gram310
private theorem box30328_28_gram308_checked : box30328_28_gram308.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram304_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram308_run box30328_28_gram308_left_eq box30328_28_gram308_right_eq box30328_28_gram309_checked box30328_28_gram310_checked

def box30328_28_gram304 : Tree 12 := .split 8 0x71a5b07374b1b3a0a150a0b571a5ba75 0 5 (124597981196696) box30328_28_gram305 box30328_28_gram308
private theorem box30328_28_gram304_checked : box30328_28_gram304.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram302_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram304_run box30328_28_gram304_left_eq box30328_28_gram304_right_eq box30328_28_gram305_checked box30328_28_gram308_checked

def box30328_28_gram302 : Tree 12 := .split 18 0xb052b210b073a051b3a0b073a172b052b271a051b3a771a5a372a172a072327072507150 5 7 (-199090701332286) box30328_28_gram303 box30328_28_gram304
private theorem box30328_28_gram302_checked : box30328_28_gram302.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram301_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram302_run box30328_28_gram302_left_eq box30328_28_gram302_right_eq box30328_28_gram303_checked box30328_28_gram304_checked

private def box30328_28_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram301_right.bind (run row30328Orientation.signs 32 0x6320327676b572b56385b265658360738563865363707630652063b860738653653263b8865365b06570637063b8b073605286a0b370b3a7b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230))).map Grid.toRows)
private def box30328_28_gram311_run0 : Option (Grid 12) := box30328_28_gram311_run0Rows.map Grid.ofRows
private theorem box30328_28_gram311_run0_eq : (box30328_28_gram301_right.bind (run row30328Orientation.signs 32 0x6320327676b572b56385b265658360738563865363707630652063b860738653653263b8865365b06570637063b8b073605286a0b370b3a7b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230)) = box30328_28_gram311_run0 := by decide +kernel

private def box30328_28_gram311_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram311_run0.bind (run row30328Orientation.signs 14 0x6320327676b572b56385b265658360738563865363707630652063b8))).map Grid.toRows)
private def box30328_28_gram311_run32 : Option (Grid 12) := box30328_28_gram311_run32Rows.map Grid.ofRows
private theorem box30328_28_gram311_run32_eq : (box30328_28_gram311_run0.bind (run row30328Orientation.signs 14 0x6320327676b572b56385b265658360738563865363707630652063b8)) = box30328_28_gram311_run32 := by decide +kernel

private theorem box30328_28_gram311_run : box30328_28_gram301_right.bind (run row30328Orientation.signs 46 0x6320327676b572b56385b265658360738563865363707630652063b860738653653263b8865365b06570637063b8b073605286a0b370b3a7b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230) = box30328_28_gram311_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x6320327676b572b56385b265658360738563865363707630652063b860738653653263b8865365b06570637063b8b073605286a0b370b3a7b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230 box30328_28_gram311_run0_eq (box30328_28_gram311_run32_eq)

def box30328_28_gram311 : Tree 12 := .close 46 0x6320327676b572b56385b265658360738563865363707630652063b860738653653263b8865365b06570637063b8b073605286a0b370b3a7b0738073a8538753a6726572a3726372a0726072b352b052b27153703270725071507230
private theorem box30328_28_gram311_checked : box30328_28_gram311.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram301_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram311_run (by decide +kernel)

def box30328_28_gram301 : Tree 12 := .split 5 0xa051a172725071502150 0 7 (107688636678228) box30328_28_gram302 box30328_28_gram311
private theorem box30328_28_gram301_checked : box30328_28_gram301.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram300_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram301_run box30328_28_gram301_left_eq box30328_28_gram301_right_eq box30328_28_gram302_checked box30328_28_gram311_checked

private def box30328_28_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram300_right.bind (run row30328Orientation.signs 12 0xb3a0b0a5a372a051a0b5a172b052b2713270725071502150))).map Grid.toRows)
private def box30328_28_gram312_run0 : Option (Grid 12) := box30328_28_gram312_run0Rows.map Grid.ofRows
private theorem box30328_28_gram312_run0_eq : (box30328_28_gram300_right.bind (run row30328Orientation.signs 12 0xb3a0b0a5a372a051a0b5a172b052b2713270725071502150)) = box30328_28_gram312_run0 := by decide +kernel

private theorem box30328_28_gram312_run : box30328_28_gram300_right.bind (run row30328Orientation.signs 12 0xb3a0b0a5a372a051a0b5a172b052b2713270725071502150) = box30328_28_gram312_run0 :=
  box30328_28_gram312_run0_eq

private def box30328_28_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram312_run0 0 0 0 7 (107688636678228) false).map Grid.toRows)
private def box30328_28_gram312_left : Option (Grid 12) := box30328_28_gram312_leftRows.map Grid.ofRows
private theorem box30328_28_gram312_left_eq : splitChild? row30328Orientation.signs box30328_28_gram312_run0 0 0 0 7 (107688636678228) false = box30328_28_gram312_left := by decide +kernel

private def box30328_28_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram312_run0 0 0 0 7 (107688636678228) true).map Grid.toRows)
private def box30328_28_gram312_right : Option (Grid 12) := box30328_28_gram312_rightRows.map Grid.ofRows
private theorem box30328_28_gram312_right_eq : splitChild? row30328Orientation.signs box30328_28_gram312_run0 0 0 0 7 (107688636678228) true = box30328_28_gram312_right := by decide +kernel

private def box30328_28_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram312_left.bind (run row30328Orientation.signs 32 0x807380528750825082768073867280528750825087308276807380528750873082b68073867280528750873082b68653805263b882b68653637063b88253605286a082308073a8538753a6726572a37263726072537032707250))).map Grid.toRows)
private def box30328_28_gram313_run0 : Option (Grid 12) := box30328_28_gram313_run0Rows.map Grid.ofRows
private theorem box30328_28_gram313_run0_eq : (box30328_28_gram312_left.bind (run row30328Orientation.signs 32 0x807380528750825082768073867280528750825087308276807380528750873082b68073867280528750873082b68653805263b882b68653637063b88253605286a082308073a8538753a6726572a37263726072537032707250)) = box30328_28_gram313_run0 := by decide +kernel

private def box30328_28_gram313_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram313_run0.bind (run row30328Orientation.signs 13 0x8073805287508250827680738672805287508250873082768073))).map Grid.toRows)
private def box30328_28_gram313_run32 : Option (Grid 12) := box30328_28_gram313_run32Rows.map Grid.ofRows
private theorem box30328_28_gram313_run32_eq : (box30328_28_gram313_run0.bind (run row30328Orientation.signs 13 0x8073805287508250827680738672805287508250873082768073)) = box30328_28_gram313_run32 := by decide +kernel

private theorem box30328_28_gram313_run : box30328_28_gram312_left.bind (run row30328Orientation.signs 45 0x807380528750825082768073867280528750825087308276807380528750873082b68073867280528750873082b68653805263b882b68653637063b88253605286a082308073a8538753a6726572a37263726072537032707250) = box30328_28_gram313_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x807380528750825082768073867280528750825087308276807380528750873082b68073867280528750873082b68653805263b882b68653637063b88253605286a082308073a8538753a6726572a37263726072537032707250 box30328_28_gram313_run0_eq (box30328_28_gram313_run32_eq)

def box30328_28_gram313 : Tree 12 := .close 45 0x807380528750825082768073867280528750825087308276807380528750873082b68073867280528750873082b68653805263b882b68653637063b88253605286a082308073a8538753a6726572a37263726072537032707250
private theorem box30328_28_gram313_checked : box30328_28_gram313.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram312_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram313_run (by decide +kernel)

private def box30328_28_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram312_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_28_gram314_run0 : Option (Grid 12) := box30328_28_gram314_run0Rows.map Grid.ofRows
private theorem box30328_28_gram314_run0_eq : (box30328_28_gram312_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_28_gram314_run0 := by decide +kernel

private theorem box30328_28_gram314_run : box30328_28_gram312_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_28_gram314_run0 :=
  box30328_28_gram314_run0_eq

def box30328_28_gram314 : Tree 12 := .close 1 0x7150
private theorem box30328_28_gram314_checked : box30328_28_gram314.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram312_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram314_run (by decide +kernel)

def box30328_28_gram312 : Tree 12 := .split 12 0xb3a0b0a5a372a051a0b5a172b052b2713270725071502150 0 7 (107688636678228) box30328_28_gram313 box30328_28_gram314
private theorem box30328_28_gram312_checked : box30328_28_gram312.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram300_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram312_run box30328_28_gram312_left_eq box30328_28_gram312_right_eq box30328_28_gram313_checked box30328_28_gram314_checked

def box30328_28_gram300 : Tree 12 := .split 2 0xa8b5ba75 0 5 (130234429369519) box30328_28_gram301 box30328_28_gram312
theorem box30328_28_gram300_checked : box30328_28_gram300.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram299_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram300_run box30328_28_gram300_left_eq box30328_28_gram300_right_eq box30328_28_gram301_checked box30328_28_gram312_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
