module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1155

private def images : List Nat := [
  0x232d4501d2408d06100eb50478c9480118e30a9782152239958015791848232d3701558184825993701558184802856610c9aba1233a0c20256509148100c758c35d648100c46291375a917100c9d8c35d6085004625249732d160086152cf42a5101a0223ab6532692399002ad230914232ce02a903091220808531c79d2d0a090055a2e2326791a8085d6c2392301a12111d4429967008235a6d442ab80082359cd44aab341d79008da204a0094831197941d57118a042a811a570185281149ab996b118a03a6811a1503096a08cf92910100865518f44ad10118e12a9032257100864514d84acf3004475a096526b300448490b75a8d0309411a0f52256038958184dbc90a11812429858d2ce300447424965aab100c4442af54aed100c444a0f552ed7100cac0c35de4830808941c55d6cc100c45225165a8f1180eac1056de4a70082342ad44aeb1180e849056de8a11810921457d2cc0100c740c35d6480119734a0a1228e01195341ca122576008e12a903225655e8f920456c0c01d53375d60341a59918903aca11a15a118903aca11a13011d3608d7a291055191ba0457c8c01d57774d2023227308044524fb35706a28f14ae401a0b552cf920456c0c03080444a0fa35770388cb40cbac902b29f11228401a4d01195740cbbc9028008c11a4f522963004a2424963af47aa33122c401a8da1151032c8119d3a21af14ae401a0b008d242891a598e100d022913732d499151032c8119d56115303ac811a15040d2bb8834d58a55991a20457c8c0a21af14ac401a0b44a8dbc0455b8c045a4dac0455b8c054a8fba0456c0c04514fbc8456c0c071189042ca11a550119371855b410a23153b3809ac0c2b119102a8e30912611d302ad030914a214fb48456c0c001a1571053b3148a01844c6eb19df20588e62851a4906b9e91549e0121a50508c71853b410a3c676655202396355a8f920456c0c058ea985da0349e55104044ead7c4f7501849de833c5e87248c042ca11a5589ed3551e0121a5a01448de433bda83400223a7653135010c274d8bbd531301c49de035d5a87c5561228401a4d42a8fbc8456c0c022a91b30099b8c293514142e4019cbbb512142a4019cba3d561224401a0d25151b30099b8c2700c2856655dd2c8180223ab353137552ef920456c0c0012ceac0cb9b5028950f55a60132a705890628537510601af0ab8834cd8a74c04342ea121b5010c2855cb95d2c58e1775520232673400274eaa23137010c27558b85d33a2aef920456c0c00128cb38cb9c10220142b55878cd2e22af1a30099b8c2a300412a50321f7532d1a20457c8c010144a49077ddb0,
  0x100d2459457d22c100c8559858d26e011cc11a5152297011d58184dbc90a010467315785533b468a64ce0239230104685eaf93569011938d9433be88b369282c602392703882342f4449ab01a17ab8834cd8abd600349aa121e5011d5bc0c35b648bd58012a32321e501193ab8c35de0830292838834dd8a30257838834d58a2018eac0c35de4801046855cd95d692018e848c35de8820195740c35de4861276501d4408d02398a042a811a57231d002ad2309142020e608d3b291455840656702392795e00351aa121e52380cb4d2aa44e32400c7552ab4ce3010468399495d69b4d4c754e024123201d6608d1a2912b558012a32321e5bae5075460231273004475613626eb100c455249646ef23271b280fa2046300448564972eed100869510b836cf508089d58589eee10086a214d93ed12326a03aa811a170090a21a5563a171008654a8d43ef11008644a8b836ef011d09184dbd10a100c46594974e91100c4559136468f0118eac0c35de483004474e16626ab030938d9433be88bd1b282c6023927b51b282c60239276008255a7443e2703895bc0c35b64801a4223a16532a901a8223a13532e92004c756074aef201182342af44aebaa46e65a6022a27918176be835962812ac0451f0349a5508168bd07995b401182341d444aeb0118234a0f452eb2004a655c79a6f0611d3b2811a2046bac70951a0321e5011d0309979215495d60351ec122252005563a074aef2232757015781848012123098fa215655a60151f0321a58100b4d5cd19e767100b4cecd19e34b4e2a654e02392371189ac00bbc8c285ea0349aa121e520056531c79a6b07119580157918482326e02ad0309140118233ab2442eb610138d9433be88710159b1433c6c81180d7a2cb2c6939b091b280fa2046611d650214408d21228055a2e232670118255a32451e7011c25327445a2761013ab8c35de0803091a284fbc9061100e651478da4825991a280f92046231d3b2811a2046a118a03ac811a133080a44a056d2ce30808859c55ce8c9918a03ac811a1524d89b380bac0c2040d7ab8834cd8a1100c551077da5050808950878d98e73089b400bac8c273089ac00bbc8c2b3089a380b9c0c2b30899b80bac0c2b118a03a8811a13038d3b1051a3148040d571053b3148200467314985a939b089b380bac0c2a3089b380b9c0c22326a03ac811a15aa46e85d60349a57118a042c811a559d4ec55a20121e50120e608d7a29120246e85560349a5011cc11a14522570118e81855b490a00082341cd44aab25994501d2408d0231d650214408d2040963098f92154008c851213b31d5019d0112d242994,
  0x71016aa57199c6db4ea0129f0321a59c6ca654e023923bd660341aa121e5800c223ab653269b0940451f0349a530044756f164d2b100c455a8964e2f710105a6b768cf38da8a64ce023923b524a644e023923030959d9433c5e870082342f4449ab01852855c55dd2c008c8951457de2c0185784dc55d52c942e0351aa121e5bca9072c60231276008255a32451e70088eade074adb2201cb4cecd19e340088caddc79a5700104675ead82d331aef075520232671a6ae85d60349a5008d0bd5c55a66c01193a2851bbd0640806b3e2ba34b3b00d47c5036966a0309012a92321f7040c223ab65326900806a35e992cb158ef075520232674504095dae3416548eae85d60349a51280643e37a34b334802a3db6444ab010467558b85d3301191a284fbc9061008ca49478dde823269ab80bbc0c21008aa49077ddb0009149188bbc1cc508046566975cf11008c522878d9f230048956056dd6e1008a452477d9b00119411a0f52256]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x8280280b9ac8209fb00fd354073c0e835ce2005cd6a016f20062dab022ee7016c6240a428c04f9dc022ee680c9fac072c4e0327eb81717a809edb802e73a01cd6700b9cf402de3a002543)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (50, 0x3983ac24724011a8140895aa03a466a21f7b8103579060db5c306dac1f6a560f755407baaa42737b8139c000e914c8748a6802bebc015f320e60eb86c81a029d1be14e8b808e145048912435c624123b9c0cf9dc0470a302d5c1e16ab0d0bcd68860daa8306e64179aea0b570705aac302b43d214e9580a749f053a37829d16e11c28e09ce2584e71b0244882122440002476848ee6402beee11c28d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (28, 0x12392088d40a850c614234ffa0f785609d9ee843ef7621f7ef0f76c384e6f7427380426e73212f1970057d6002be5a19eedf11a8058538efc29c78019f1cd0cf8e60538ef82d36e6139c010b4db90978cb402beaa015f2a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (28, 0x1665f70cc318c6417962ccbed18a7dc8c8306862a0062ccbe91665f60c0dc742735ba30371e16dcca8bdac5459980e2bdbf915ee0585e71f42f39442ee92316c89c85e34082718742ccbea15edfc0af6fac547460294cc7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (57, 0x381ba823f477118e444661928330c931905f48c82fa070374c45b56a22282591141248657e43c18542169e7907bc6881d2fe3818991fba610fbd2a47bea0a3734581e0c248eed9c42735c430372f181b970eed9c05b733437345b1e0c270eed9b8776cde3ade5f1caf270e513542f38fe179ca40bce5605e72286e68a82ee41116c89d05e34105b2280178d0c09c61d84e310470312e373ec51b9f5c0d973dc6abf2c355f921aafbb0d57cfc54746e34ba2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x1906160c830ac989c584c4e2a25b17f8cc3190641798314fce18a7dd0c8306c62a00842d3d925b17c0c0dc802735bc30372116dccb0fbb3d094c5e43add802437ac85e71f82f394649692016c89d85e340c271878365b5b242f921217c74547462294cc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 7 87 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x2839e713da4b49dcf9a4d4fd4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x4178dfa077608dbf04881de612b2f24959133cfe9c8c80caa83fa74a1fd39a8fccea67de36d33ab0d99d5834f79dba52dd683e6f309ef3b60ca901a6548083d67351eb3a50dcee2279f1f9296dd31b7e08cefe1ec546dda3cf8fd14b6ea0f0f0f477f0f92b9e261d9cebcebc5ee72cf493867269d1db40d6c5f06750cf39f3ac9cb3d2cb755d471de1d38673f1c33a60dfed2c6e77102e79c11b7e094d9b5be6b62f735387c973cebcd3f0f46871fa2dde261596ea0b1dbb467561729626719d583ca5bc9252c4cf332f309952028c8c6da63e7cf31725e186a5b0b755e0609f9a2ff66d164c4e4b1dbae5e75502efaab94b7004a720f45cf3932961ef9461474b778a45a0e092b2e0196441fcb1dbb0573c522ba1009590f84ab1c12546dd8296e0194e41fca587c251851e),
      (9, 0x71dda6422793a0d778d089db0835e612b2eb419d584cf9da905fed00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xfcceb275e2f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (71, 0x25b433d31eda097d5ca42279525f574d089dba96d60d4b6b0da5f57412dac2697d5cd4beae7a5f57492fabae96d60f4b6b0b95913391d8e7695c73f4a640425320351d8e7894c80a45aae99ef3ca8f9bbc67bcf2749a39fa492aa122b5c06df822463b87a456b7d15f04a8c77103b39c1241da591f900a8ec73d46a6961c7786ce19d0070ce9a373b87a2be088d9b5c06a70f6457c119a1c7e4acb74c8c771145aaeba2d574916ab9e8af824332ec1225c6fcc7cf9c62e4b930d4b017fb350b26268876ed14402b99597004b220f48775573b39c99590f7d0deaa085051d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (31, 0x22d572940bb4c9f473b3d672327d1cf5429c9aa14e9a50a740281786d429d30a14e7e502f0e95caba916ab9a9e6d004fa39e1cf9d4cbbdda253b1344f366a151b75ca762729e6cda2b95782747e6938900a9a4f494de6962693d2d3252c099296c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x51b25ca8d92f144cf9ca267cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (24, 0x53a0a82a1784d4e8336a5e09a54b340a9d05394bc11aa6b75c53a0cca9b460d4bc13aa5f05453a0ab2a1783d4e8342a5e09b52740aa9d05514bc11ca6b75e53a0cfa9b46154bc13ca4e357)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x11882a08c41564620a723105511883368c41a14620ccab0dd7118833eac375e57ef09abf783d56c11aab608e577340aad82695ad02aab609b55b82a2ad827558a306ad635755b04f2b1461556e074aac52a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (80, 0x5e3901b01b8a98fef66bf74b1647bcbb1fded18ddac0c06e2c5fba59b1bb5896aead2bf74ae5abab5ad1d4f17ee95ec56e1359b13cacd8a1185e398c4f724603777b0f888187c442c2f1cd53bbaa305d4ad7d6c78c06ef15fba63afad91d71ccfcbd6b115b78b4af1c81165baf0b2dd745b78b42e9d5cd71cd08b8e68a5df746adfd3fd6de2d8b6f16b5cf7c42efd53174eaeab9ef89596e9b2cb74c96de2ceb5756c5c73442dfd3f96de2d4b6f16d5abab72d1d51166c26ab3613459b13a2cd89c562a91cb15eee58aa46ac57bb562a93ab2dd4858aa4e2c57bf962a930b154a258af7cac57c1562a92eb154a1585a92ac57be162be08b0b52a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 6 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (29, 0xddc29b6ee14eb71070da0863adb4f5b437761b6bcb75b3ed82d8f7f06bfbe6359997dabee80d4e6b531717034e95690edd1e87754d697ac0345cc49a086d8cff53d6760e8b35969999ea42ccf52065fa8fab53ea195e020c9eead)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x6ffa8837fd445bde158def0a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (67, 0x393d545f2db96f865ab797a993cf7c05efea64f65f017a308bbd5de3de8c230f3eeaf6ffa8937bc5d5e5ea3ef1cfa86ffa90b7fd481c7ead2f077b3733901b9589e5c9ea78e3f56b76b6b03c1ded1deef2eecf4ae767a58bafb8a9cac508eeee13767a57bb5b589d9e966ebee2c74ae9b3a575e1d4ccfce561357533443a99a29d4cd08def1676f78b437bc5a5cac4e8def16d6f78b5389be21bde2d6def16c74ae993a575d1d1d622e5613473ba7f39dd3fdc0dd1ae3f56c70bab9b99c811cac4e2e4f54471fab7389be25c2eaeae0754c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (64, 0x8e76e5c6dd5463571b11938d87c331a463c7ba2eee5f1643d179f78a455c22229f0cef55b9189fc33c4bc22223b72310857d87f8e643fc73616c4410ef72486bbaa428d8f219ea570b622175f777bafbbc6146c8eecf4c784b1704219ad60fccbefcee8f8312ad415dd0208efe0aecf5b81bbe6409cb7602ed82ffc31d803761bff0db1fde624fd75807e7aa6b15d4f5f4a93afa548e7d2a4c3e95289f4a938fa548d7d2a4bbecd495f4a942e95d487d2f773e97be5f4be0afa5efe7d2f76be97be1f66a54fa5f04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 2, 0, 2, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (53, 0x12ff57f62b724adbc5d562a95eb15f105b78562dbc29a0fccf72ef21797790ccbbc8625ac27d2d62889629c0cb14dfe58a70d2c538495fbc7c8dbabe4cc22f2661189578f71b9dcbe46de2929c3d194213c49dd5fd9fdc932654af932f884954e064aa70d25537f92a9c2491c04246dd5b22429b91214ec87070e4083a31de5ab8ef31a32bca1199ea24d6667b8fb09f47bc8663de42f1f62888f790c477969999ea20ccf511)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1155
