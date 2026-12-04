import Welds.PNPOriginalCNFBitstreamDecoderExact

#print axioms PNPOriginalCNFSyntax.decodeCNF_empty
#print axioms PNPOriginalCNFSyntax.decodeCNF_reject_empty_stream
#print axioms PNPOriginalCNFSyntax.decodeLiteral_reject_missing_marker

example : PNPOriginalCNFSyntax.decodeCNF 0
    (PNPOriginalCNFSyntax.encodeCNF ([] : PNPOriginalCNFSyntax.CNF 0)) = some [] := by decide
