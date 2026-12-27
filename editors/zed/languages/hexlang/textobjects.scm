(function
  body: (block
    "{"
    (_)* @function.inside
    "}")) @function.around

(struct body: (fields "{" (_)* @class.inside "}")) @class.around
(union body: (fields "{" (_)* @class.inside "}")) @class.around
(trait body: (block "{" (_)* @class.inside "}")) @class.around
(impl body: (block "{" (_)* @class.inside "}")) @class.around

(comment)+ @comment.around
(doc_comment)+ @comment.around
(block_comment) @comment.around
