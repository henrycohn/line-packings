module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box06.Bounds

/-! # Gram checks for row 18909 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram131_left.bind (run row18909Orientation.signs 1 0x9051))).map Grid.toRows)
private def box18909_6_gram132_run0 : Option (Grid 12) := box18909_6_gram132_run0Rows.map Grid.ofRows
private theorem box18909_6_gram132_run0_eq : (box18909_6_gram131_left.bind (run row18909Orientation.signs 1 0x9051)) = box18909_6_gram132_run0 := by decide +kernel

private theorem box18909_6_gram132_run : box18909_6_gram131_left.bind (run row18909Orientation.signs 1 0x9051) = box18909_6_gram132_run0 :=
  box18909_6_gram132_run0_eq

private def box18909_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram132_run0 0 0 1 9 (50914250039888) false).map Grid.toRows)
private def box18909_6_gram132_left : Option (Grid 12) := box18909_6_gram132_leftRows.map Grid.ofRows
private theorem box18909_6_gram132_left_eq : splitChild? row18909Orientation.signs box18909_6_gram132_run0 0 0 1 9 (50914250039888) false = box18909_6_gram132_left := by decide +kernel

private def box18909_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram132_run0 0 0 1 9 (50914250039888) true).map Grid.toRows)
private def box18909_6_gram132_right : Option (Grid 12) := box18909_6_gram132_rightRows.map Grid.ofRows
private theorem box18909_6_gram132_right_eq : splitChild? row18909Orientation.signs box18909_6_gram132_run0 0 0 1 9 (50914250039888) true = box18909_6_gram132_right := by decide +kernel

private def box18909_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram132_left.bind (run row18909Orientation.signs 3 0x619454914391))).map Grid.toRows)
private def box18909_6_gram133_run0 : Option (Grid 12) := box18909_6_gram133_run0Rows.map Grid.ofRows
private theorem box18909_6_gram133_run0_eq : (box18909_6_gram132_left.bind (run row18909Orientation.signs 3 0x619454914391)) = box18909_6_gram133_run0 := by decide +kernel

private theorem box18909_6_gram133_run : box18909_6_gram132_left.bind (run row18909Orientation.signs 3 0x619454914391) = box18909_6_gram133_run0 :=
  box18909_6_gram133_run0_eq

private def box18909_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram133_run0 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18909_6_gram133_left : Option (Grid 12) := box18909_6_gram133_leftRows.map Grid.ofRows
private theorem box18909_6_gram133_left_eq : splitChild? row18909Orientation.signs box18909_6_gram133_run0 0 0 3 9 (-89930292986378) false = box18909_6_gram133_left := by decide +kernel

private def box18909_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram133_run0 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18909_6_gram133_right : Option (Grid 12) := box18909_6_gram133_rightRows.map Grid.ofRows
private theorem box18909_6_gram133_right_eq : splitChild? row18909Orientation.signs box18909_6_gram133_run0 0 0 3 9 (-89930292986378) true = box18909_6_gram133_right := by decide +kernel

private def box18909_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram133_left.bind (run row18909Orientation.signs 32 0xa9712130321092a5a1952153a971213032105397a195215375a172a1a9715397a195759375a1a291a971a195a971a195a9719251a195425361526532a9716395a1957693653263906397719343919031))).map Grid.toRows)
private def box18909_6_gram134_run0 : Option (Grid 12) := box18909_6_gram134_run0Rows.map Grid.ofRows
private theorem box18909_6_gram134_run0_eq : (box18909_6_gram133_left.bind (run row18909Orientation.signs 32 0xa9712130321092a5a1952153a971213032105397a195215375a172a1a9715397a195759375a1a291a971a195a971a195a9719251a195425361526532a9716395a1957693653263906397719343919031)) = box18909_6_gram134_run0 := by decide +kernel

private def box18909_6_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram134_run0.bind (run row18909Orientation.signs 8 0xa9712130321092a5a1952153a9712130))).map Grid.toRows)
private def box18909_6_gram134_run32 : Option (Grid 12) := box18909_6_gram134_run32Rows.map Grid.ofRows
private theorem box18909_6_gram134_run32_eq : (box18909_6_gram134_run0.bind (run row18909Orientation.signs 8 0xa9712130321092a5a1952153a9712130)) = box18909_6_gram134_run32 := by decide +kernel

private theorem box18909_6_gram134_run : box18909_6_gram133_left.bind (run row18909Orientation.signs 40 0xa9712130321092a5a1952153a971213032105397a195215375a172a1a9715397a195759375a1a291a971a195a971a195a9719251a195425361526532a9716395a1957693653263906397719343919031) = box18909_6_gram134_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0xa9712130321092a5a1952153a971213032105397a195215375a172a1a9715397a195759375a1a291a971a195a971a195a9719251a195425361526532a9716395a1957693653263906397719343919031 box18909_6_gram134_run0_eq (box18909_6_gram134_run32_eq)

private def box18909_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram134_run32 0 0 5 9 (75364528846224) false).map Grid.toRows)
private def box18909_6_gram134_left : Option (Grid 12) := box18909_6_gram134_leftRows.map Grid.ofRows
private theorem box18909_6_gram134_left_eq : splitChild? row18909Orientation.signs box18909_6_gram134_run32 0 0 5 9 (75364528846224) false = box18909_6_gram134_left := by decide +kernel

private def box18909_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram134_run32 0 0 5 9 (75364528846224) true).map Grid.toRows)
private def box18909_6_gram134_right : Option (Grid 12) := box18909_6_gram134_rightRows.map Grid.ofRows
private theorem box18909_6_gram134_right_eq : splitChild? row18909Orientation.signs box18909_6_gram134_run32 0 0 5 9 (75364528846224) true = box18909_6_gram134_right := by decide +kernel

private def box18909_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram134_left.bind (run row18909Orientation.signs 32 0x6395619581436532432121303210429664324231432121303210429664322130321042966395653264324231213032102195213032105397429692a56395a1952195653275a1a971a9514380539792a5a19575a16491a291a971a9514051a19561955491))).map Grid.toRows)
private def box18909_6_gram135_run0 : Option (Grid 12) := box18909_6_gram135_run0Rows.map Grid.ofRows
private theorem box18909_6_gram135_run0_eq : (box18909_6_gram134_left.bind (run row18909Orientation.signs 32 0x6395619581436532432121303210429664324231432121303210429664322130321042966395653264324231213032102195213032105397429692a56395a1952195653275a1a971a9514380539792a5a19575a16491a291a971a9514051a19561955491)) = box18909_6_gram135_run0 := by decide +kernel

private def box18909_6_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram135_run0.bind (run row18909Orientation.signs 18 0x639561958143653243212130321042966432423143212130321042966432213032104296))).map Grid.toRows)
private def box18909_6_gram135_run32 : Option (Grid 12) := box18909_6_gram135_run32Rows.map Grid.ofRows
private theorem box18909_6_gram135_run32_eq : (box18909_6_gram135_run0.bind (run row18909Orientation.signs 18 0x639561958143653243212130321042966432423143212130321042966432213032104296)) = box18909_6_gram135_run32 := by decide +kernel

private theorem box18909_6_gram135_run : box18909_6_gram134_left.bind (run row18909Orientation.signs 50 0x6395619581436532432121303210429664324231432121303210429664322130321042966395653264324231213032102195213032105397429692a56395a1952195653275a1a971a9514380539792a5a19575a16491a291a971a9514051a19561955491) = box18909_6_gram135_run32 :=
  run_from_eq row18909Orientation.signs 32 18 0x6395619581436532432121303210429664324231432121303210429664322130321042966395653264324231213032102195213032105397429692a56395a1952195653275a1a971a9514380539792a5a19575a16491a291a971a9514051a19561955491 box18909_6_gram135_run0_eq (box18909_6_gram135_run32_eq)

private def box18909_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram135_run32 0 0 1 9 (35489179062933) false).map Grid.toRows)
private def box18909_6_gram135_left : Option (Grid 12) := box18909_6_gram135_leftRows.map Grid.ofRows
private theorem box18909_6_gram135_left_eq : splitChild? row18909Orientation.signs box18909_6_gram135_run32 0 0 1 9 (35489179062933) false = box18909_6_gram135_left := by decide +kernel

private def box18909_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram135_run32 0 0 1 9 (35489179062933) true).map Grid.toRows)
private def box18909_6_gram135_right : Option (Grid 12) := box18909_6_gram135_rightRows.map Grid.ofRows
private theorem box18909_6_gram135_right_eq : splitChild? row18909Orientation.signs box18909_6_gram135_run32 0 0 1 9 (35489179062933) true = box18909_6_gram135_right := by decide +kernel

private def box18909_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram135_left.bind (run row18909Orientation.signs 32 0x618461838653814363926172653243a192a172a176915391a291a95192518541a931a431a4212130321086ba85a953a971a993a7a397a8b6429692a5a4956495a195619471939853865321538543814364726172653272a1a891a691769174915491a39153914391a2917291a971a951925185419831))).map Grid.toRows)
private def box18909_6_gram136_run0 : Option (Grid 12) := box18909_6_gram136_run0Rows.map Grid.ofRows
private theorem box18909_6_gram136_run0_eq : (box18909_6_gram135_left.bind (run row18909Orientation.signs 32 0x618461838653814363926172653243a192a172a176915391a291a95192518541a931a431a4212130321086ba85a953a971a993a7a397a8b6429692a5a4956495a195619471939853865321538543814364726172653272a1a891a691769174915491a39153914391a2917291a971a951925185419831)) = box18909_6_gram136_run0 := by decide +kernel

private def box18909_6_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram136_run0.bind (run row18909Orientation.signs 27 0x618461838653814363926172653243a192a172a176915391a291a95192518541a931a431a4212130321086ba85a953a971a993a7a397))).map Grid.toRows)
private def box18909_6_gram136_run32 : Option (Grid 12) := box18909_6_gram136_run32Rows.map Grid.ofRows
private theorem box18909_6_gram136_run32_eq : (box18909_6_gram136_run0.bind (run row18909Orientation.signs 27 0x618461838653814363926172653243a192a172a176915391a291a95192518541a931a431a4212130321086ba85a953a971a993a7a397)) = box18909_6_gram136_run32 := by decide +kernel

private theorem box18909_6_gram136_run : box18909_6_gram135_left.bind (run row18909Orientation.signs 59 0x618461838653814363926172653243a192a172a176915391a291a95192518541a931a431a4212130321086ba85a953a971a993a7a397a8b6429692a5a4956495a195619471939853865321538543814364726172653272a1a891a691769174915491a39153914391a2917291a971a951925185419831) = box18909_6_gram136_run32 :=
  run_from_eq row18909Orientation.signs 32 27 0x618461838653814363926172653243a192a172a176915391a291a95192518541a931a431a4212130321086ba85a953a971a993a7a397a8b6429692a5a4956495a195619471939853865321538543814364726172653272a1a891a691769174915491a39153914391a2917291a971a951925185419831 box18909_6_gram136_run0_eq (box18909_6_gram136_run32_eq)

def box18909_6_gram136 : Tree 12 := .close 59 0x618461838653814363926172653243a192a172a176915391a291a95192518541a931a431a4212130321086ba85a953a971a993a7a397a8b6429692a5a4956495a195619471939853865321538543814364726172653272a1a891a691769174915491a39153914391a2917291a971a951925185419831
private theorem box18909_6_gram136_checked : box18909_6_gram136.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram135_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram136_run (by decide +kernel)

private def box18909_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram135_right.bind (run row18909Orientation.signs 2 0x21966194))).map Grid.toRows)
private def box18909_6_gram137_run0 : Option (Grid 12) := box18909_6_gram137_run0Rows.map Grid.ofRows
private theorem box18909_6_gram137_run0_eq : (box18909_6_gram135_right.bind (run row18909Orientation.signs 2 0x21966194)) = box18909_6_gram137_run0 := by decide +kernel

private theorem box18909_6_gram137_run : box18909_6_gram135_right.bind (run row18909Orientation.signs 2 0x21966194) = box18909_6_gram137_run0 :=
  box18909_6_gram137_run0_eq

def box18909_6_gram137 : Tree 12 := .close 2 0x21966194
private theorem box18909_6_gram137_checked : box18909_6_gram137.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram135_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram137_run (by decide +kernel)

def box18909_6_gram135 : Tree 12 := .split 50 0x6395619581436532432121303210429664324231432121303210429664322130321042966395653264324231213032102195213032105397429692a56395a1952195653275a1a971a9514380539792a5a19575a16491a291a971a9514051a19561955491 1 9 (35489179062933) box18909_6_gram136 box18909_6_gram137
private theorem box18909_6_gram135_checked : box18909_6_gram135.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram134_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram135_run box18909_6_gram135_left_eq box18909_6_gram135_right_eq box18909_6_gram136_checked box18909_6_gram137_checked

private def box18909_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram134_right.bind (run row18909Orientation.signs 32 0x10a3a04242a140a1a491a2919251a931a431a421432121a093a7a3974296219692a591a5a495a195619491a3a25364726172a05272a176917491a3915391a291a971a9514231a03121303210a3975397429692a591a5a19561952195759372936172a05272a17691a4916491a2917291a951925121303210))).map Grid.toRows)
private def box18909_6_gram138_run0 : Option (Grid 12) := box18909_6_gram138_run0Rows.map Grid.ofRows
private theorem box18909_6_gram138_run0_eq : (box18909_6_gram134_right.bind (run row18909Orientation.signs 32 0x10a3a04242a140a1a491a2919251a931a431a421432121a093a7a3974296219692a591a5a495a195619491a3a25364726172a05272a176917491a3915391a291a971a9514231a03121303210a3975397429692a591a5a19561952195759372936172a05272a17691a4916491a2917291a951925121303210)) = box18909_6_gram138_run0 := by decide +kernel

private def box18909_6_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram138_run0.bind (run row18909Orientation.signs 28 0x10a3a04242a140a1a491a2919251a931a431a421432121a093a7a3974296219692a591a5a495a195619491a3a25364726172a05272a17691))).map Grid.toRows)
private def box18909_6_gram138_run32 : Option (Grid 12) := box18909_6_gram138_run32Rows.map Grid.ofRows
private theorem box18909_6_gram138_run32_eq : (box18909_6_gram138_run0.bind (run row18909Orientation.signs 28 0x10a3a04242a140a1a491a2919251a931a431a421432121a093a7a3974296219692a591a5a495a195619491a3a25364726172a05272a17691)) = box18909_6_gram138_run32 := by decide +kernel

private theorem box18909_6_gram138_run : box18909_6_gram134_right.bind (run row18909Orientation.signs 60 0x10a3a04242a140a1a491a2919251a931a431a421432121a093a7a3974296219692a591a5a495a195619491a3a25364726172a05272a176917491a3915391a291a971a9514231a03121303210a3975397429692a591a5a19561952195759372936172a05272a17691a4916491a2917291a951925121303210) = box18909_6_gram138_run32 :=
  run_from_eq row18909Orientation.signs 32 28 0x10a3a04242a140a1a491a2919251a931a431a421432121a093a7a3974296219692a591a5a495a195619491a3a25364726172a05272a176917491a3915391a291a971a9514231a03121303210a3975397429692a591a5a19561952195759372936172a05272a17691a4916491a2917291a951925121303210 box18909_6_gram138_run0_eq (box18909_6_gram138_run32_eq)

def box18909_6_gram138 : Tree 12 := .close 60 0x10a3a04242a140a1a491a2919251a931a431a421432121a093a7a3974296219692a591a5a495a195619491a3a25364726172a05272a176917491a3915391a291a971a9514231a03121303210a3975397429692a591a5a19561952195759372936172a05272a17691a4916491a2917291a951925121303210
private theorem box18909_6_gram138_checked : box18909_6_gram138.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram134_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram138_run (by decide +kernel)

def box18909_6_gram134 : Tree 12 := .split 40 0xa9712130321092a5a1952153a971213032105397a195215375a172a1a9715397a195759375a1a291a971a195a971a195a9719251a195425361526532a9716395a1957693653263906397719343919031 5 9 (75364528846224) box18909_6_gram135 box18909_6_gram138
private theorem box18909_6_gram134_checked : box18909_6_gram134.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram133_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram134_run box18909_6_gram134_left_eq box18909_6_gram134_right_eq box18909_6_gram135_checked box18909_6_gram138_checked

private def box18909_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram133_right.bind (run row18909Orientation.signs 32 0x8296219398538653814354329251854143214380213032104296219364325432925192314231403143214380213032104296219381436392643292519231423140314321438021303210429621936392643292519231423140314321438021303210429621936392643292519231423140314321213032104296219363926432925192314231432121303210429621936392643292519231423143212130321042962193925192312130321064932193639292519231438021303210219361526532925140519231503163902130321065932153539190316390))).map Grid.toRows)
private def box18909_6_gram139_run0 : Option (Grid 12) := box18909_6_gram139_run0Rows.map Grid.ofRows
private theorem box18909_6_gram139_run0_eq : (box18909_6_gram133_right.bind (run row18909Orientation.signs 32 0x8296219398538653814354329251854143214380213032104296219364325432925192314231403143214380213032104296219381436392643292519231423140314321438021303210429621936392643292519231423140314321438021303210429621936392643292519231423140314321213032104296219363926432925192314231432121303210429621936392643292519231423143212130321042962193925192312130321064932193639292519231438021303210219361526532925140519231503163902130321065932153539190316390)) = box18909_6_gram139_run0 := by decide +kernel

private def box18909_6_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram139_run0.bind (run row18909Orientation.signs 32 0x82962193985386538143543292518541432143802130321042962193643254329251923142314031432143802130321042962193814363926432925192314231403143214380213032104296219363926432925192314231403143214380213032104296219363926432925192314231403143212130321042962193639264329251923142314321213032104296219363926432925192314231))).map Grid.toRows)
private def box18909_6_gram139_run32 : Option (Grid 12) := box18909_6_gram139_run32Rows.map Grid.ofRows
private theorem box18909_6_gram139_run32_eq : (box18909_6_gram139_run0.bind (run row18909Orientation.signs 32 0x82962193985386538143543292518541432143802130321042962193643254329251923142314031432143802130321042962193814363926432925192314231403143214380213032104296219363926432925192314231403143214380213032104296219363926432925192314231403143212130321042962193639264329251923142314321213032104296219363926432925192314231)) = box18909_6_gram139_run32 := by decide +kernel

private def box18909_6_gram139_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram139_run32.bind (run row18909Orientation.signs 32 0x829621939853865381435432925185414321438021303210429621936432543292519231423140314321438021303210429621938143639264329251923142314031432143802130321042962193639264329251923142314031))).map Grid.toRows)
private def box18909_6_gram139_run64 : Option (Grid 12) := box18909_6_gram139_run64Rows.map Grid.ofRows
private theorem box18909_6_gram139_run64_eq : (box18909_6_gram139_run32.bind (run row18909Orientation.signs 32 0x829621939853865381435432925185414321438021303210429621936432543292519231423140314321438021303210429621938143639264329251923142314031432143802130321042962193639264329251923142314031)) = box18909_6_gram139_run64 := by decide +kernel

private def box18909_6_gram139_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram139_run64.bind (run row18909Orientation.signs 13 0x8296219398538653814354329251854143214380213032104296))).map Grid.toRows)
private def box18909_6_gram139_run96 : Option (Grid 12) := box18909_6_gram139_run96Rows.map Grid.ofRows
private theorem box18909_6_gram139_run96_eq : (box18909_6_gram139_run64.bind (run row18909Orientation.signs 13 0x8296219398538653814354329251854143214380213032104296)) = box18909_6_gram139_run96 := by decide +kernel

private theorem box18909_6_gram139_run : box18909_6_gram133_right.bind (run row18909Orientation.signs 109 0x8296219398538653814354329251854143214380213032104296219364325432925192314231403143214380213032104296219381436392643292519231423140314321438021303210429621936392643292519231423140314321438021303210429621936392643292519231423140314321213032104296219363926432925192314231432121303210429621936392643292519231423143212130321042962193925192312130321064932193639292519231438021303210219361526532925140519231503163902130321065932153539190316390) = box18909_6_gram139_run96 :=
  run_from_eq row18909Orientation.signs 32 77 0x8296219398538653814354329251854143214380213032104296219364325432925192314231403143214380213032104296219381436392643292519231423140314321438021303210429621936392643292519231423140314321438021303210429621936392643292519231423140314321213032104296219363926432925192314231432121303210429621936392643292519231423143212130321042962193925192312130321064932193639292519231438021303210219361526532925140519231503163902130321065932153539190316390 box18909_6_gram139_run0_eq (run_from_eq row18909Orientation.signs 32 45 0x82962193985386538143543292518541432143802130321042962193643254329251923142314031432143802130321042962193814363926432925192314231403143214380213032104296219363926432925192314231403143214380213032104296219363926432925192314231403143212130321042962193639264329251923142314321213032104296219363926432925192314231 box18909_6_gram139_run32_eq (run_from_eq row18909Orientation.signs 32 13 0x829621939853865381435432925185414321438021303210429621936432543292519231423140314321438021303210429621938143639264329251923142314031432143802130321042962193639264329251923142314031 box18909_6_gram139_run64_eq (box18909_6_gram139_run96_eq)))

private def box18909_6_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram139_run96 0 0 5 9 (75364528846224) false).map Grid.toRows)
private def box18909_6_gram139_left : Option (Grid 12) := box18909_6_gram139_leftRows.map Grid.ofRows
private theorem box18909_6_gram139_left_eq : splitChild? row18909Orientation.signs box18909_6_gram139_run96 0 0 5 9 (75364528846224) false = box18909_6_gram139_left := by decide +kernel

private def box18909_6_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram139_run96 0 0 5 9 (75364528846224) true).map Grid.toRows)
private def box18909_6_gram139_right : Option (Grid 12) := box18909_6_gram139_rightRows.map Grid.ofRows
private theorem box18909_6_gram139_right_eq : splitChild? row18909Orientation.signs box18909_6_gram139_run96 0 0 5 9 (75364528846224) true = box18909_6_gram139_right := by decide +kernel

private def box18909_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram139_left.bind (run row18909Orientation.signs 25 0x3182813282312130321082962193985385328541321082969286219398538653653254915391925185419231823121303210))).map Grid.toRows)
private def box18909_6_gram140_run0 : Option (Grid 12) := box18909_6_gram140_run0Rows.map Grid.ofRows
private theorem box18909_6_gram140_run0_eq : (box18909_6_gram139_left.bind (run row18909Orientation.signs 25 0x3182813282312130321082962193985385328541321082969286219398538653653254915391925185419231823121303210)) = box18909_6_gram140_run0 := by decide +kernel

private theorem box18909_6_gram140_run : box18909_6_gram139_left.bind (run row18909Orientation.signs 25 0x3182813282312130321082962193985385328541321082969286219398538653653254915391925185419231823121303210) = box18909_6_gram140_run0 :=
  box18909_6_gram140_run0_eq

def box18909_6_gram140 : Tree 12 := .close 25 0x3182813282312130321082962193985385328541321082969286219398538653653254915391925185419231823121303210
private theorem box18909_6_gram140_checked : box18909_6_gram140.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram139_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram140_run (by decide +kernel)

private def box18909_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram139_right.bind (run row18909Orientation.signs 10 0x9632926163212130321021966194619291329251))).map Grid.toRows)
private def box18909_6_gram141_run0 : Option (Grid 12) := box18909_6_gram141_run0Rows.map Grid.ofRows
private theorem box18909_6_gram141_run0_eq : (box18909_6_gram139_right.bind (run row18909Orientation.signs 10 0x9632926163212130321021966194619291329251)) = box18909_6_gram141_run0 := by decide +kernel

private theorem box18909_6_gram141_run : box18909_6_gram139_right.bind (run row18909Orientation.signs 10 0x9632926163212130321021966194619291329251) = box18909_6_gram141_run0 :=
  box18909_6_gram141_run0_eq

def box18909_6_gram141 : Tree 12 := .close 10 0x9632926163212130321021966194619291329251
private theorem box18909_6_gram141_checked : box18909_6_gram141.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram139_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram141_run (by decide +kernel)

def box18909_6_gram139 : Tree 12 := .split 109 0x8296219398538653814354329251854143214380213032104296219364325432925192314231403143214380213032104296219381436392643292519231423140314321438021303210429621936392643292519231423140314321438021303210429621936392643292519231423140314321213032104296219363926432925192314231432121303210429621936392643292519231423143212130321042962193925192312130321064932193639292519231438021303210219361526532925140519231503163902130321065932153539190316390 5 9 (75364528846224) box18909_6_gram140 box18909_6_gram141
private theorem box18909_6_gram139_checked : box18909_6_gram139.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram133_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram139_run box18909_6_gram139_left_eq box18909_6_gram139_right_eq box18909_6_gram140_checked box18909_6_gram141_checked

def box18909_6_gram133 : Tree 12 := .split 3 0x619454914391 3 9 (-89930292986378) box18909_6_gram134 box18909_6_gram139
private theorem box18909_6_gram133_checked : box18909_6_gram133.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram132_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram133_run box18909_6_gram133_left_eq box18909_6_gram133_right_eq box18909_6_gram134_checked box18909_6_gram139_checked

private def box18909_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram132_right.bind (run row18909Orientation.signs 3 0x435154919051))).map Grid.toRows)
private def box18909_6_gram142_run0 : Option (Grid 12) := box18909_6_gram142_run0Rows.map Grid.ofRows
private theorem box18909_6_gram142_run0_eq : (box18909_6_gram132_right.bind (run row18909Orientation.signs 3 0x435154919051)) = box18909_6_gram142_run0 := by decide +kernel

private theorem box18909_6_gram142_run : box18909_6_gram132_right.bind (run row18909Orientation.signs 3 0x435154919051) = box18909_6_gram142_run0 :=
  box18909_6_gram142_run0_eq

private def box18909_6_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram142_run0 0 0 3 9 (-89930292986378) false).map Grid.toRows)
private def box18909_6_gram142_left : Option (Grid 12) := box18909_6_gram142_leftRows.map Grid.ofRows
private theorem box18909_6_gram142_left_eq : splitChild? row18909Orientation.signs box18909_6_gram142_run0 0 0 3 9 (-89930292986378) false = box18909_6_gram142_left := by decide +kernel

private def box18909_6_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram142_run0 0 0 3 9 (-89930292986378) true).map Grid.toRows)
private def box18909_6_gram142_right : Option (Grid 12) := box18909_6_gram142_rightRows.map Grid.ofRows
private theorem box18909_6_gram142_right_eq : splitChild? row18909Orientation.signs box18909_6_gram142_run0 0 0 3 9 (-89930292986378) true = box18909_6_gram142_right := by decide +kernel

private def box18909_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram142_left.bind (run row18909Orientation.signs 23 0x61526532659163212130321021966195619464539253653263916395619464536152653253416390639743919031))).map Grid.toRows)
private def box18909_6_gram143_run0 : Option (Grid 12) := box18909_6_gram143_run0Rows.map Grid.ofRows
private theorem box18909_6_gram143_run0_eq : (box18909_6_gram142_left.bind (run row18909Orientation.signs 23 0x61526532659163212130321021966195619464539253653263916395619464536152653253416390639743919031)) = box18909_6_gram143_run0 := by decide +kernel

private theorem box18909_6_gram143_run : box18909_6_gram142_left.bind (run row18909Orientation.signs 23 0x61526532659163212130321021966195619464539253653263916395619464536152653253416390639743919031) = box18909_6_gram143_run0 :=
  box18909_6_gram143_run0_eq

def box18909_6_gram143 : Tree 12 := .close 23 0x61526532659163212130321021966195619464539253653263916395619464536152653253416390639743919031
private theorem box18909_6_gram143_checked : box18909_6_gram143.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram142_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram143_run (by decide +kernel)

private def box18909_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram142_right.bind (run row18909Orientation.signs 2 0x90316390))).map Grid.toRows)
private def box18909_6_gram144_run0 : Option (Grid 12) := box18909_6_gram144_run0Rows.map Grid.ofRows
private theorem box18909_6_gram144_run0_eq : (box18909_6_gram142_right.bind (run row18909Orientation.signs 2 0x90316390)) = box18909_6_gram144_run0 := by decide +kernel

private theorem box18909_6_gram144_run : box18909_6_gram142_right.bind (run row18909Orientation.signs 2 0x90316390) = box18909_6_gram144_run0 :=
  box18909_6_gram144_run0_eq

private def box18909_6_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram144_run0 0 0 5 9 (75364528846224) false).map Grid.toRows)
private def box18909_6_gram144_left : Option (Grid 12) := box18909_6_gram144_leftRows.map Grid.ofRows
private theorem box18909_6_gram144_left_eq : splitChild? row18909Orientation.signs box18909_6_gram144_run0 0 0 5 9 (75364528846224) false = box18909_6_gram144_left := by decide +kernel

private def box18909_6_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram144_run0 0 0 5 9 (75364528846224) true).map Grid.toRows)
private def box18909_6_gram144_right : Option (Grid 12) := box18909_6_gram144_rightRows.map Grid.ofRows
private theorem box18909_6_gram144_right_eq : splitChild? row18909Orientation.signs box18909_6_gram144_run0 0 0 5 9 (75364528846224) true = box18909_6_gram144_right := by decide +kernel

private def box18909_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram144_left.bind (run row18909Orientation.signs 25 0x2196619591656194645392536392615265326391213032102196619464536395615265326593439163904395925354919051))).map Grid.toRows)
private def box18909_6_gram145_run0 : Option (Grid 12) := box18909_6_gram145_run0Rows.map Grid.ofRows
private theorem box18909_6_gram145_run0_eq : (box18909_6_gram144_left.bind (run row18909Orientation.signs 25 0x2196619591656194645392536392615265326391213032102196619464536395615265326593439163904395925354919051)) = box18909_6_gram145_run0 := by decide +kernel

private theorem box18909_6_gram145_run : box18909_6_gram144_left.bind (run row18909Orientation.signs 25 0x2196619591656194645392536392615265326391213032102196619464536395615265326593439163904395925354919051) = box18909_6_gram145_run0 :=
  box18909_6_gram145_run0_eq

def box18909_6_gram145 : Tree 12 := .close 25 0x2196619591656194645392536392615265326391213032102196619464536395615265326593439163904395925354919051
private theorem box18909_6_gram145_checked : box18909_6_gram145.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram144_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram145_run (by decide +kernel)

private def box18909_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram144_right.bind (run row18909Orientation.signs 12 0xa195a971a19561526532a97163904395a195659392539051))).map Grid.toRows)
private def box18909_6_gram146_run0 : Option (Grid 12) := box18909_6_gram146_run0Rows.map Grid.ofRows
private theorem box18909_6_gram146_run0_eq : (box18909_6_gram144_right.bind (run row18909Orientation.signs 12 0xa195a971a19561526532a97163904395a195659392539051)) = box18909_6_gram146_run0 := by decide +kernel

private theorem box18909_6_gram146_run : box18909_6_gram144_right.bind (run row18909Orientation.signs 12 0xa195a971a19561526532a97163904395a195659392539051) = box18909_6_gram146_run0 :=
  box18909_6_gram146_run0_eq

private def box18909_6_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram146_run0 0 0 1 9 (66339321016843) false).map Grid.toRows)
private def box18909_6_gram146_left : Option (Grid 12) := box18909_6_gram146_leftRows.map Grid.ofRows
private theorem box18909_6_gram146_left_eq : splitChild? row18909Orientation.signs box18909_6_gram146_run0 0 0 1 9 (66339321016843) false = box18909_6_gram146_left := by decide +kernel

private def box18909_6_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_6_gram146_run0 0 0 1 9 (66339321016843) true).map Grid.toRows)
private def box18909_6_gram146_right : Option (Grid 12) := box18909_6_gram146_rightRows.map Grid.ofRows
private theorem box18909_6_gram146_right_eq : splitChild? row18909Orientation.signs box18909_6_gram146_run0 0 0 1 9 (66339321016843) true = box18909_6_gram146_right := by decide +kernel

private def box18909_6_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram146_left.bind (run row18909Orientation.signs 30 0x219692a561946472617272a176917491a2917291a9719251213032104296a195619471936453925342532153653272a1549153914391a291a9719251))).map Grid.toRows)
private def box18909_6_gram147_run0 : Option (Grid 12) := box18909_6_gram147_run0Rows.map Grid.ofRows
private theorem box18909_6_gram147_run0_eq : (box18909_6_gram146_left.bind (run row18909Orientation.signs 30 0x219692a561946472617272a176917491a2917291a9719251213032104296a195619471936453925342532153653272a1549153914391a291a9719251)) = box18909_6_gram147_run0 := by decide +kernel

private theorem box18909_6_gram147_run : box18909_6_gram146_left.bind (run row18909Orientation.signs 30 0x219692a561946472617272a176917491a2917291a9719251213032104296a195619471936453925342532153653272a1549153914391a291a9719251) = box18909_6_gram147_run0 :=
  box18909_6_gram147_run0_eq

def box18909_6_gram147 : Tree 12 := .close 30 0x219692a561946472617272a176917491a2917291a9719251213032104296a195619471936453925342532153653272a1549153914391a291a9719251
private theorem box18909_6_gram147_checked : box18909_6_gram147.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram146_left = true :=
  Tree.checkToFrom_close_eq box18909_6_gram147_run (by decide +kernel)

private def box18909_6_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_6_gram146_right.bind (run row18909Orientation.signs 17 0x21966195619492536532643263915341423121303210429621966194645354914391))).map Grid.toRows)
private def box18909_6_gram148_run0 : Option (Grid 12) := box18909_6_gram148_run0Rows.map Grid.ofRows
private theorem box18909_6_gram148_run0_eq : (box18909_6_gram146_right.bind (run row18909Orientation.signs 17 0x21966195619492536532643263915341423121303210429621966194645354914391)) = box18909_6_gram148_run0 := by decide +kernel

private theorem box18909_6_gram148_run : box18909_6_gram146_right.bind (run row18909Orientation.signs 17 0x21966195619492536532643263915341423121303210429621966194645354914391) = box18909_6_gram148_run0 :=
  box18909_6_gram148_run0_eq

def box18909_6_gram148 : Tree 12 := .close 17 0x21966195619492536532643263915341423121303210429621966194645354914391
private theorem box18909_6_gram148_checked : box18909_6_gram148.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram146_right = true :=
  Tree.checkToFrom_close_eq box18909_6_gram148_run (by decide +kernel)

def box18909_6_gram146 : Tree 12 := .split 12 0xa195a971a19561526532a97163904395a195659392539051 1 9 (66339321016843) box18909_6_gram147 box18909_6_gram148
private theorem box18909_6_gram146_checked : box18909_6_gram146.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram144_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram146_run box18909_6_gram146_left_eq box18909_6_gram146_right_eq box18909_6_gram147_checked box18909_6_gram148_checked

def box18909_6_gram144 : Tree 12 := .split 2 0x90316390 5 9 (75364528846224) box18909_6_gram145 box18909_6_gram146
private theorem box18909_6_gram144_checked : box18909_6_gram144.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram142_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram144_run box18909_6_gram144_left_eq box18909_6_gram144_right_eq box18909_6_gram145_checked box18909_6_gram146_checked

def box18909_6_gram142 : Tree 12 := .split 3 0x435154919051 3 9 (-89930292986378) box18909_6_gram143 box18909_6_gram144
private theorem box18909_6_gram142_checked : box18909_6_gram142.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram132_right = true :=
  Tree.checkToFrom_split_eq box18909_6_gram142_run box18909_6_gram142_left_eq box18909_6_gram142_right_eq box18909_6_gram143_checked box18909_6_gram144_checked

def box18909_6_gram132 : Tree 12 := .split 1 0x9051 1 9 (50914250039888) box18909_6_gram133 box18909_6_gram142
theorem box18909_6_gram132_checked : box18909_6_gram132.checkToFrom row18909Orientation.signs (fun _ => false) box18909_6_gram131_left = true :=
  Tree.checkToFrom_split_eq box18909_6_gram132_run box18909_6_gram132_left_eq box18909_6_gram132_right_eq box18909_6_gram133_checked box18909_6_gram142_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
