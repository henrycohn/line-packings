module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1297

private def images : List Nat := [
  0xa45960104b9b8c801189bc68b19df27d102bc9a401a0bb4d8e0104bac0c89b080b2a903090f01193a59433c5e89d5c620190409569b080b3aa811a0b6de46a21e400951bc5940104b9b8c801189bce8b19e2f72480b42aa11a4d0184a23213addc9201c964ecb19e34b4542a21e401a4d99d8abd220121e5202a974d8b19e369a480b3aaa11a0d012d4128d17b512ab502b4264019cbbbd42922a401a0dbc542a21e401a4d01292128cfbb5108cd96010cfa28489d5cc010d1b28484cc80abaea11a0d6d2505dc6023927a3d02bc9a401a0b711378540b6c8c2711358580b6c8c274196010d3a284848dd0ad960349a51291201997ac08e1214c01255bb8d065a34010cf9284875994010d192848859cc010d3a284875a6c010d1a28486554271216400d212004532b283ae72018983a471aef40184a23213ad9c920189756071aef2341cc102565111434112009d7a288caae0e9d8602312764dc6202d04095401048819d46caeb34a0e10115611560088e341155de4da454c9d8e02392383a462019440956756062019240956010d050a976a24f0104871ab26c2ebbb6505d460239270088c33a554de0b48dd0bd560349a512216019559b88c1225001957ab88c012121194d7d116202a9732071aef2011d7119556c112011d0119576c91472480ac2ea11a4db4480a2a4e3090d12004b2a70732a764c80b2a903090f0104862a747da270104855a326d1e70388a30af49220d0388a30a16a224d15c04a222e62a67bd402919ec5222501233658c35d5c8239378540b6c8c28cc80b2a8e3090d102d3239493c594bc480a2a4e3090d01ab3758834c58a5b650ad86023927a4480b2a4e3090d012757584b6c0c800af53408b4cdcc102d1231133bd5402e0e9d0602312704480a2a4e3090d0028f128d12b512611337580bac0c26113574c0bbc0c293606a22c40094fa3d42922e401a0d93502b42a4019cbbb606922840094f33a1200997a208a1291201995b408e34248009d7a288c201d6650478c9480088c81a49abaeb01046b326b83aa963a76010d1a2848849cc010d5b284820195838c35de4864c80b3aa811a0b20193758c35d60801046b398b942a9941cc010d5b2848232345580f9204601a121208fbd14c01292128cdbc10e2313574c0bbc0c29c480b32a8119cb00a54520878d98ebc480a3268119cbbb646a21e400951b4c02a29f0321a58d94220192419d564eae0104bbc0c864d42201d441a17bca0e5d46023127a36505dc6023927659c62029040952b3234010cf9284875a06201924095492155858456b8c0742ac010d3b2848b3a6c010d1a2848bc1d4448c56a840,
  0x22a20b3268119d50118650a5672215011c262a903225749180b3a6a11a1503089bce8b19e2f5da0e9d060231279808281af4521ed6a242b42a4019cb6c2e6922840094f7100c9d92aa44e361140b3a6811a156cae6a21e400951b3a66201904095492282b41a4019cb5d60e9d8602312763a66202d04095492282bc1a4019cb011cc128d1b511210086a49177416d742a620192409569b236010cfa2848aba6c010d1b2848800c440a5662a8f89180b2a8e309126008650a968224fb804471a74532290104881af47c9ab95c02a19ec522259c5960104bab8c8acd8e0104bbc0c8646760104bab8c801048b2a326d1e7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x250400145e302472b0326c30250aa01464d00e898)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x6c5df04c6fc0146fb04d3c006c5de0545df0545de0153c00153be04c6fb04d00804d3be)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x7f523)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x972540970af08f09c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xcf09c0af0af0b65000af254)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 3, 0, 5, 2, 0, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x218fd623a6f026c84127c7b623a6ed26c84506c6461b472a181b1e1b472523ac9f23a6ee1a613d02555302555423aca023a6ef25696724e9e423a6ec22689a16343e04d434218fda183d892071831fdae7183d811e674a06c6450545e6181d761b53c9181d821c21d81b53c71dab011d9a9c1c189602611e1b503f181d881b5038183190183d7d1a6287025f8b025f8c1831a0183d8a19f13119f12f183d8217e30116344404d42b10135c1561211016c81561220e1329144f440e132813c7320e132a1245b610170a11ce1e10170b0fbe9f0e16940d7399)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x52d26252d26152d26351c7091b50133cd7991a6285025f883ceb0b3cd79a5071284d71983ceb104f5be63cd7b43cd7b34d71a94d71a74d71974d71963cd77d3cd77c4ef1634d71a64ce13a4bd54d3f6ae54ac8b449631c48f33d3f6adf3cd7b548f34448f34547c0a347c0a547b8fa453d224441553ec81e465d72453da64441a03ec81c43e0a23ec81d42ed0541a75d40b7633ec81b40d1883f6aea3ec8393cd7a607f49707f4983d60053cd7723beff53ab4d2392712394ab138371538517937399737113c37399637113b31c80611ce0f31c80736737435c5e135c5e033d0cb34dd1233d0cc325f9d33d0ca326fad31c805144f493046ed3046ec2ec8562ff35f2ec8552de4ab2c3d382c3d372b37232b371f2983852a83e929838628053c),
      (61, 0x540fd453d23463d76762d62660562460562751c70c1b470f6154604657460255524657be4657b84657b74657bd60567d6056814bd551540fd353d23c5f71aa1fdae83cd77f5ef73851c70b1b501f3cd79b1a6286025f8a5d45c85c534f5b61155a53bc4f5be74f5df63cd7b73cd7b659787d57f3e958784d57f3e83cd7803cd77e56f81355eaa34bd54e4bd54a52d22f52d23152d23952d23552d23052d23352d23b52d23752d23252d23a52d236540fd553d23852d264)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x7470c973f8430971e9726d91726e58726e5664c01471f2560972121448551448566e64ab70f35f6e64e33673896e64e46d70fe6e643b6f6f356e643c6d6ddd6c98da1448576c98d96be4a90e19696af2390e196a6962fa6845af67538a66661065f49a64b6ce08ed7008ed71)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x81e4c93cd97b856e6a0af24e3ec9338474a283e49582f21e81e2eb3ec93a3cd97e07f47807f4793d60323cd96f80e5467fe2c47cf09e0b63cf7e62a47e63037dc0157cf09d0b64597bd5c77a6a4e79c72978317a783d7077739b0af25376e324757104)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x9c630b87e80988cc2088cc1a87e8899c62ac9b710188c8539ad35588c85499675698a4bf97689b93c64e95233e953b0f94739a96eebd953af09473c093c64b92a8a991e80890c6518fa8ac8e5ef58db8eb8cd4448b45e58a53ca894b4988cf3387e89d86979a869799)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 5, 1, 0, 0, 3, 0, 5, 2, 0, 1] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x9f1bf39ec5999de7b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 3, 0, 5, 2, 0, 1] 8 55 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x90c5e68cc72a8cd03f8cd3c9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 5, 2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 0, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 3, 0, 5, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1297
