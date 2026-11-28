module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1886

private def images : List Nat := [
  0x11d61315581912b3880aa662341abb41029b6a033965a2880946e6121af92880852e6121af5323711015920ceb3a69600878d142532771100fa20d0b3e8a99e20231233100254d90451f780048238d6929948808c32857a3912310025458e44a974919604dd4508d06008e32855bc11254902bbe80341a573080b266612a9172880b4d8612291118047560a65a699b229b00877d1420308e4de7558cf149194059d2508d0b8048238d2a29915da0674e82011899808c140d6a290f6caf03510e2004a7100264ec8552275d60674ec201189011d3609478da881008c35249bba0b4b080b468233a6b4b080a46e233a6b83935600879d9424b080a46c612a4fb3a753100d8204a7a880a46e2332698b080b266233aab7a880b4682332697a88095e861220d8a880a3ec61224d110066595075533859c664e82011498d2f3609474b8808aacfa00876c9029b2d1500877d10280048238d2a29968915604d94408ce6008e32856ac1126008e32854b41128510254ac60118f800ce220559b15663880b2662342aba4102bb640339657d902546860119362880a46c61224f9d9c682ea0121a56288095a861220f94102ab6e033965800ce22056a31528919605153718489008c32854b39107c902bb680341657d90254a8601191b115404592408ce6115604dd4408d0110066494875a91118047490a65a1530804455cc54a173100255a8d449f18808c32855b3912110066468b75a698b297500877c9028915405992408cea0804430d2541d68100251992452ce1100665a6b75531aba69600878d9429c6cca0d20229e7acecc88d20229e7ba9f1a00834cd86bd5cc98d2022a278aa971100d920ce800ce22057a3152800ce22053b315473269b00878d14283aa9600879d9428919305955718486008e32855b41127de8a99e2023123a8048238d692991a8048238d792991ba040a3e4c22a279bad53100d8204a74eacb0d2022a2774ecca0d2022a27756cc98d2022a27551f1b00834cd8661154059d2408d06a040b468e22a6761002546d2451e79228a15a0c200ce1180474a0965aab9228a15e0c200ceac2ce3490c2004aa115205990408ce0308ea09478de4811804742c96526b308044424f55a8d92040b3e8c22a2792040a3eec22a27ab8d0600899d942a808c33a1650912138c09c2aa231373100264dd042a9763a75310178204a742b73100d9204a7a880956c61220d8a880a3ee61224d74a06a2ee0121a58a99411017920ce72880a32c612251641d6310159204a8b080b2a8233a698a880a32c61224f5008c15e54719107008c3561650912110066514883ad353080b468233a69,
  0x22a3604d94408ce0119632853ab910a59c66464201149742a9600879d942011d63284dac1121008a44a877d9b022a3405992408ce0119432853b3910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 9, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0xdc5e60cc72a0cd03f0cd3c90b96930a9d620a9d860a9d8a0930240864ab07bd6206d3d705218b04aa4403c6bd03c6ae0263eb004a6e0169040049ee)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 7, 3, 0, 3, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x114dc21069800fc8550e99990e999b0ea7ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 9, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 6, 9, 7, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 9, 7, 3, 0, 3, 0, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 6, 9, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 6, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 9, 7, 3, 0, 3, 0, 4, 1] 5 21 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 7, 9, 7, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 7, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 7, 9, 7, 3, 0, 3, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 7, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 9, 7, 3, 0, 3, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0x342688334a7d32922431928c3098f82f9a472e63af2198f52099b92e64382e64372d495629cf3128e8882c4d262c4b4a2b4a4f2a5a8529cf3228e8a323c6ea274a86274a87274a88269477259478241c5d241c5e241c69241c6a23c6ba2299bf2198f42099b71e3aef1d3f381cb58c1f99901e3b0e1d3f0e1cb58e17149d1ba86218687117144c18687214334717149e19a86b1aaadd19a86c18687417144d166783159f8d143348131e2b131e2c121c16131e3b131e3c121c28121c22)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x3ba20a371ca9371c863ac5f1391ead380ad7371c600fa43f3612092d45eb359c85359ca8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x511e2e572af6511e2d572af7371c5f56a18f55e11255e116469407469408540b8c5310ce481fb7481fb8529771511e2c511e2a50e808004952371c5e371c5c4fd3554e297b4d4c2044ccfc4c67314b97434693c64693c74a433b49a39c49a39d481fd2481fbf479f42479f43469fb9469fba45467f44cd0743c5b242b025052185052186413e9404a93704a9383c149c4017734017a54017a44017894017883f3e983e45e30049c93dc6013c1277)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x511e31004aaf4017994017983f3e966dce943f3e95004aa86c45e53353ca6a62ac6b71016a630b28e8092c4b4929cf3328e89d69979a69979929c85368d35529c85467675629cc2029cc1a28e8891e3af06673c05dc64b1e233e1e3b0f66739a65eebd1ba8a964e8080dc65119a8ac635ef562b8eb0cd44449bb3a49bb3b49bb4749bb486145b16145b244c80a5ee36d44c80b5b4ae55a0a675a0a68599263599264589a15589a1649bb5749bb581e3b0461453b6045351e3aee5f60391e3b055ee3115dc6230cd4381e234e1e3b1a5b4ad65b4adc1e3b155b4ad45b4ada1e233d1e3b0d5b4c915b4c965c07e75a084a5a084b5c07e85a08515a08525c07dd37174a5b4ae45a0a445a0a455994725994730b93cb589c98589c990a9c260a9c2a),
      (23, 0x72631e71e81700273700273849a37549a376511e3071e814511e2f00270f44cb4970bce244cb296fe86f0026dc0026dd6ec33b49a38649a3876db1e76db1e8002703002704)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 9, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 9, 7, 3, 0, 3, 0, 4, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x75940a511e2b76a8a9759255371ca8371c8574c5eb371c5d0fc8534017724017a3739265739275)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 9, 7, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [10, 9, 7, 3, 0, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (28, 0x811bf380c599871de086c59c7d92ff7d9300811bf17ca292811bf0859e82811bbf83d370811b9b8459f2811bc083d3718238ec811bf280c59a7fe7b17e67b37d93017ca3337b9f1a7a64a879498978723a774a9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 3, 0, 4, 1] 11 302 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 3, 0, 4, 1] 10 158 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 4, 1] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 2, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 2, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 0, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1886
